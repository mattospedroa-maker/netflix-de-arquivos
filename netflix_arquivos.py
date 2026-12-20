"""
Netflix de Arquivos
------------------
Catálogo visual para organizar seus próprios arquivos.

Recursos:
- Capas, palavras-chave, gêneros, participantes e classificação.
- Sinopse manual ou buscada na Wikipédia.
- "Preencher tudo": sinopse, capa, gêneros, participantes (máx. 7),
  diretor e estúdio via Wikipédia/Wikidata, guiado pelo tipo do item.
- Pastas/grupos e seleção múltipla de episódios.
- Busca, sugestões, filtros e tags clicáveis.
- Carrosséis animados, recomendações e linha "Continuar".
- Modo "Grade" (biblioteca) alternativo aos carrosséis, com a
  preferência salva no próprio banco.
- Ordenação (A-Z, recentes, acessos, favoritos, aleatória) e filtros
  combinados (gênero, participante, classificação, acesso, favoritos
  e coleção).
- Favoritos (coração) e coleções personalizadas.
- Controle de arquivos acessados e reset de pastas.
- Preservação de rolagem ao atualizar e editar.
- Localização de pastas não cadastradas no diretório selecionado.
- Importar pasta: prévia editável, ordem natural, temporada/episódio
  sugeridos, grupos por subpasta, duplicatas e importação para item
  novo ou existente (varredura em segundo plano, com cancelamento).
- Filmes, séries, animes etc. buscam no TMDB sozinhos ao cadastrar: só os
  campos vazios são preenchidos, outras capas trocam a escolha com um
  clique e «Usar outra fonte» abre a pesquisa completa.
- Pesquisa de metadados em várias fontes (Wikipédia/Wikidata, TMDB e
  Open Library) com revisão campo a campo: nada é sobrescrito sem marcar.
- Seleção múltipla e edição em lote (gêneros, palavras-chave,
  participantes, classificação, capa) com prévia e transação única.
- Organizar arquivos de um item: renomear rótulos em lote, reordenar,
  mover entre grupos, criar/renomear grupos, remover só do catálogo.
- Capas: enquadramento (preencher/ajustar/original), troca, remoção.
- Segurança: aviso de título/caminho repetido, alterações não salvas,
  desfazer exclusão + lixeira, backups (SQLite backup API), pacote ZIP
  (banco + capas) com manifesto versionado e restauração validada.
- Cadastro guiado em 4 passos (alternativo ao formulário tradicional).

Dependência opcional para capas:
    pip install Pillow

TMDB: o .exe gerado pelo GitHub já vem com a chave (injetada no build a
partir dos secrets do repositório, nunca gravada no código). Rodando o .py,
defina a variável de ambiente TMDB_API_KEY ou informe a chave em
«Dados → 🔑 Chave do TMDB» (ou no aviso da pesquisa), que também
sobrescreve a embutida. Backups ficam em «backups/», ao lado do
banco. Arquivos de mídia nunca são movidos, renomeados nem apagados.

Execução:
    python netflix_arquivos.py
"""

import base64
import functools
import webbrowser
import os
import sys
import math
import time
import random
import sqlite3
import subprocess
import platform
import shutil
import traceback
import threading
import queue
import io
import json
import re
import stat
import unicodedata
import urllib.request
import urllib.error
import urllib.parse
import zlib

from collections import OrderedDict, deque, namedtuple
from dataclasses import dataclass
from datetime import datetime
from pathlib import Path
from typing import Optional

import tkinter as tk
from tkinter import ttk, filedialog, messagebox, simpledialog

try:
    from PIL import Image, ImageTk
    PIL_DISPONIVEL = True
    FILTRO_REDIM = getattr(Image, "Resampling", Image).LANCZOS
except ImportError:
    PIL_DISPONIVEL = False
    FILTRO_REDIM = None


def _ativar_alta_resolucao():
    """
    Avisa o Windows que o app desenha no tamanho real da tela. Sem isso, em
    escalas como 125% ou 150%, o Windows amplia a janela inteira como uma
    foto e tudo (capas e textos) fica borrado. Devolve a escala da tela
    (1.0 = 100%). NETFLIX_ESCALA=1.25, por exemplo, força uma escala manual.
    """
    manual = os.environ.get("NETFLIX_ESCALA", "").replace(",", ".").strip()

    if os.name == "nt":
        try:
            import ctypes

            try:
                ctypes.windll.shcore.SetProcessDpiAwareness(1)
            except Exception:
                ctypes.windll.user32.SetProcessDPIAware()
        except Exception:
            pass

    try:
        if manual:
            return min(4.0, max(1.0, float(manual)))
    except ValueError:
        pass

    if os.name == "nt":
        try:
            import ctypes

            dc = ctypes.windll.user32.GetDC(0)
            dpi = ctypes.windll.gdi32.GetDeviceCaps(dc, 88)  # LOGPIXELSX
            ctypes.windll.user32.ReleaseDC(0, dc)
            return min(4.0, max(1.0, dpi / 96.0))
        except Exception:
            pass

    return 1.0


ESCALA_TELA = _ativar_alta_resolucao()


def px(valor):
    """Converte um tamanho pensado em 100% para a escala da tela."""
    return int(round(valor * ESCALA_TELA))


def px_geo(texto):
    """'900x540' (pensado em 100%) -> mesmo tamanho na escala da tela."""
    largura, altura = texto.split("x")
    return f"{px(int(largura))}x{px(int(altura))}"


TAM_CAPA = (px(140), px(200))
LIMITE_LINHAS_VIRTUAIS = 8   # acima disso, os carrosséis são virtualizados
ESCALA_MAX_CAPA = 1.5      # maior zoom usado (hover do card)
COLUNAS_GRID = 7

# Transição entre telas (fade out -> troca -> fade in).
# Use FADE_ATIVO = False para desligar (ex.: Linux sem compositor,
# onde a transparência de janela é ignorada).
FADE_ATIVO = True
FADE_SAIDA_MS = 70         # fade out + espera + fade in ≈ 210 ms no total
FADE_ENTRADA_MS = 110

ATRASO_BUSCA_MS = 250      # espera ao digitar antes de refazer a tela

# Preenchimento automático (botão "Preencher tudo")
MAX_PARTICIPANTES_AUTO = 7
MAX_PALAVRAS_CHAVE_AUTO = 8
MAX_GENEROS_AUTO = 4       # cada gênero vira uma linha na tela inicial
MAX_DIRETORES_AUTO = 3
MAX_ESTUDIOS_AUTO = 3
USER_AGENT = "NetflixDeArquivos/1.0 (catalogo pessoal)"
TIPOS_SUGERIDOS = (
    "Filme", "Série", "Desenho", "Anime", "Documentário", "Novela",
    "Livro", "Mangá", "História em quadrinhos", "Álbum musical",
    "Música", "Jogo", "Curso"
)
MAX_BOTOES_TIPO = 15       # botões de tipos já usados no cadastro
COLUNAS_BOTOES_TIPO = 5

SEPARADOR_ARQ = "||"
SEPARADOR_LISTA = "\n"
MARCADOR_GRUPO = "###G###"
SEM_PASTA_LABEL = "(Arquivos diretos — sem pasta)"

COR_BOTAO_NORMAL = "#e50914"
COR_BOTAO_NORMAL_ATIVO = "#b00710"
COR_BOTAO_ACESSADO = "#4a0608"
COR_BOTAO_ACESSADO_ATIVO = "#330406"

COR_BOTAO_ASSISTIDO = "#16351c"        # marcado como assistido pelo usuário
COR_BOTAO_ASSISTIDO_ATIVO = "#0f2614"
COR_ULTIMO_ARQUIVO = "#f5c518"         # contorno do último arquivo aberto

COR_PASTA_NORMAL = "#333333"
COR_PASTA_COMPLETA = "#1a1a1a"

FUNDO = "#0a0a0a"
FUNDO_CARD = "#141414"
COR_DESTAQUE = "#e50914"
COR_FAVORITO = "#ff3b47"
COR_APAGADA = "#9a9a9a"

# Navegação: modos de visualização, ordenações e filtros
MODO_CARROSSEIS = "carrosseis"
MODO_GRADE = "grade"
MODOS_VISUAIS = (
    (MODO_CARROSSEIS, "🎞 Carrosséis"),
    (MODO_GRADE, "▦ Grade"),
)
PREFERENCIA_MODO = "modo_visual"

ORDEM_NOME_ASC = "nome_asc"
ORDEM_PADRAO = ORDEM_NOME_ASC
ORDENACOES = (
    (ORDEM_NOME_ASC, "Nome (A → Z)"),
    ("nome_desc", "Nome (Z → A)"),
    ("recentes", "Adicionados recentemente"),
    ("acessados_recentes", "Acessados recentemente"),
    ("nunca_primeiro", "Nunca acessados primeiro"),
    ("favoritos_primeiro", "Favoritos primeiro"),
    ("aleatoria", "Ordem aleatória"),
)

ACESSO_TODOS = "todos"
ACESSO_NUNCA = "nunca"
ACESSO_JA = "acessados"
OPCOES_ACESSO = (
    (ACESSO_TODOS, "Todos"),
    (ACESSO_NUNCA, "Nunca acessados"),
    (ACESSO_JA, "Acessados"),
)
OPCOES_FAVORITOS = (("todos", "Todos"), ("favoritos", "Somente favoritos"))

SCHEMA_VERSAO = 5          # PRAGMA user_version do banco já migrado
# v4: gêneros no formato «Filme de X» viram «X».
# v3: «O que é?» (coluna tipo) é a ÚNICA fonte da classificação da linha.
# A coluna antiga `classificacao` continua existindo (nada é apagado) e é
# mantida igual ao tipo ao salvar; na leitura vale o tipo e, só se ele
# estiver vazio, o valor antigo.
SQL_CLASSIFICACAO = "COALESCE(NULLIF(TRIM(tipo), ''), classificacao)"

# Importação de pastas
CATEGORIAS_ARQUIVO = {
    "Vídeos": {
        ".mp4", ".mkv", ".avi", ".mov", ".wmv", ".flv", ".webm", ".m4v",
        ".mpg", ".mpeg", ".ts", ".m2ts", ".3gp", ".ogv", ".rmvb",
    },
    "Áudio": {
        ".mp3", ".flac", ".wav", ".aac", ".ogg", ".m4a", ".wma", ".opus",
        ".ape", ".alac",
    },
    "Documentos": {
        ".pdf", ".epub", ".mobi", ".azw3", ".cbz", ".cbr", ".doc",
        ".docx", ".txt", ".odt", ".rtf", ".djvu", ".xls", ".xlsx",
        ".ppt", ".pptx", ".md",
    },
    "Imagens": {
        ".jpg", ".jpeg", ".png", ".gif", ".bmp", ".webp", ".tif", ".tiff",
    },
    "Legendas": {".srt", ".ass", ".ssa", ".sub", ".vtt"},
}
CATEGORIA_OUTROS = "Outros"
CATEGORIAS_PADRAO = ("Vídeos", "Áudio", "Documentos")
ARQUIVOS_IGNORADOS = {"thumbs.db", "desktop.ini", ".ds_store"}
MODO_AGRUPAR_AUTO = "auto"
MODO_AGRUPAR_SUBPASTAS = "subpastas"
MODO_AGRUPAR_TEMPORADAS = "temporadas"
MODO_AGRUPAR_UNICO = "unico"
MODOS_AGRUPAMENTO = (
    (MODO_AGRUPAR_AUTO, "Automático (sugerido)"),
    (MODO_AGRUPAR_SUBPASTAS, "Uma pasta por subpasta"),
    (MODO_AGRUPAR_TEMPORADAS, "Por temporada detectada"),
    (MODO_AGRUPAR_UNICO, "Tudo em um só grupo"),
)
MARCA_ROTULO_OUTROS = "Outros arquivos"

# Backups e lixeira
PASTA_BACKUPS_NOME = "backups"
FORMATO_BACKUP = "netflix-de-arquivos-backup"
VERSAO_FORMATO_BACKUP = 1
BACKUP_RETENCAO_PADRAO = 10
BACKUP_INTERVALO_HORAS_PADRAO = 24
LIXEIRA_DIAS_PADRAO = 30
PREF_BACKUP_RETENCAO = "backup_retencao"
PREF_BACKUP_INTERVALO = "backup_intervalo_horas"
PREF_BACKUP_ULTIMO_AUTO = "backup_ultimo_auto"
PREF_TMDB_CHAVE = "tmdb_api_key"
PREF_TMDB_AVISO_DISPENSADO = "tmdb_aviso_dispensado"
URL_CHAVE_TMDB = "https://www.themoviedb.org/settings/api"


# ---------- Utilitários ----------

def caminho_base():
    if getattr(sys, "frozen", False):
        return os.path.dirname(sys.executable)
    return os.path.dirname(os.path.abspath(__file__))


DB_PATH = os.path.join(caminho_base(), "catalogo.db")
PASTA_CAPAS = os.path.join(caminho_base(), "capas")
AVISO_DESFAZER_MS = 12000
TAM_PREVIA_FORM = (px(84), px(120))       # prévia da capa no formulário de cadastro
LIMITE_BUSCA_AUTO_S = 45          # a busca automática nunca gira para sempre
COR_ERRO_BUSCA = "#b00020"
COR_AVISO_BUSCA = "#b36b00"
MIN_EPISODIOS_GRADE = 12      # a partir daqui os arquivos viram grade
LARGURA_CELULA_EPISODIO = px(270) # largura-alvo de cada coluna da grade
MAX_COLUNAS_EPISODIOS = 4


def partes_tags(texto):
    return [p.strip() for p in (texto or "").split(",") if p.strip()]


PREFIXOS_GENERO = frozenset((
    "filme", "filmes", "serie", "series", "anime", "animes",
    "documentario", "documentarios", "desenho", "desenhos",
    "novela", "novelas"))
LIGACOES_GENERO = frozenset(("de", "do", "da", "dos", "das"))


def limpar_genero(tag):
    """
    «Filme de mistério», «Anime de ação», «Série de comédia» -> «Mistério»,
    «Ação», «Comédia»: o gênero é só o assunto; o tipo já diz se é filme,
    série ou anime. Tags sem esse prefixo (ex.: «Ficção científica»,
    «Filme noir») ficam como estão.
    """
    palavras = (tag or "").split()

    if (
        len(palavras) >= 3
        and normalizar_texto(palavras[0]) in PREFIXOS_GENERO
        and normalizar_texto(palavras[1]) in LIGACOES_GENERO
    ):
        resto = " ".join(palavras[2:])
        return resto[:1].upper() + resto[1:]

    return " ".join(palavras)


def limpar_generos(texto):
    """Campo 'a, b, c' com cada gênero limpo e sem repetições (caixa/acento)."""
    vistos, resultado = set(), []

    for tag in partes_tags(texto):
        limpo = limpar_genero(tag)
        chave = normalizar_texto(limpo)

        if limpo and chave not in vistos:
            vistos.add(chave)
            resultado.append(limpo)

    return ", ".join(resultado)


def organizar_em_linhas(container, widgets, espaco=4):
    """
    Dispõe os widgets (filhos de `container`) em quantas linhas forem
    necessárias para caber na largura, e refaz isso quando a largura muda.
    Usa place() para medir cada botão pelo próprio tamanho.
    """
    estado = {"largura": -1}

    def aplicar(forcar=False):
        if not widget_existe(container):
            return

        largura = container.winfo_width()

        if largura <= 1 or (largura == estado["largura"] and not forcar):
            return

        estado["largura"] = largura
        x = y = linha_altura = 0

        for w in widgets:
            if not widget_existe(w):
                continue

            larg, alt = w.winfo_reqwidth(), w.winfo_reqheight()

            if x and x + larg > largura:
                x, y = 0, y + linha_altura + espaco
                linha_altura = 0

            w.place(x=x, y=y)
            x += larg + espaco
            linha_altura = max(linha_altura, alt)

        container.configure(height=y + linha_altura + espaco)

    container.bind("<Configure>", lambda e: aplicar(), add="+")
    container.after_idle(lambda: aplicar(True))
    return aplicar


def widget_existe(widget):
    try:
        return bool(widget.winfo_exists())
    except tk.TclError:
        return False


def cancelar_job(widget, job):
    if job is not None:
        try:
            widget.after_cancel(job)
        except tk.TclError:
            pass


def bbox_conteudo(canvas):
    """
    Área do conteúdo. Se uma grade virtualizada está na tela, o fim dela
    (`_fim_virtual`) conta como parte do conteúdo mesmo sem widgets lá:
    a posição de rolagem fica correta sem criar uma janela gigante.
    """
    bbox = canvas.bbox("all")
    fim = getattr(canvas, "_fim_virtual", None)

    if fim is not None:
        if bbox:
            bbox = (bbox[0], bbox[1], bbox[2], max(bbox[3], fim))
        else:
            bbox = (0, 0, 1, fim)

    return bbox


def atualizar_scrollregion(canvas):
    try:
        bbox = bbox_conteudo(canvas)
        canvas.configure(scrollregion=bbox or (0, 0, 0, 0))
        return bbox
    except tk.TclError:
        return None


def capturar_scroll(canvas):
    try:
        return canvas.yview()[0]
    except tk.TclError:
        return 0.0


def posicao_no_canvas(widget, canvas):
    """
    (x, y) de `widget` nas coordenadas do canvas de rolagem, somando os
    deslocamentos dentro do frame embutido (que fica em 0,0). Não depende
    da posição na tela, que só é atualizada no próximo redesenho do canvas
    (e ficaria atrasada logo após rolar).
    """
    x = y = 0

    try:
        while widget is not None and widget.master is not canvas:
            x += widget.winfo_x()
            y += widget.winfo_y()
            widget = widget.master
    except tk.TclError:
        return 0, 0

    return x, y


def observar_rolagem(canvas, funcao):
    """
    Avisa `funcao()` sempre que a visão vertical do canvas muda. Serve à
    grade virtualizada: ela monta os cards da área visível. Dispara pelo
    yscrollcommand do Tk (qualquer mudança) e, de forma síncrona, pela roda
    e pelas animações via notificar_rolagem() — assim os cards já existem
    no mesmo quadro em que a área aparece.
    """
    ouvintes = getattr(canvas, "_ouvintes_rolagem", None)

    if ouvintes is None:
        ouvintes = canvas._ouvintes_rolagem = []
        canvas.configure(
            yscrollcommand=lambda *_: notificar_rolagem(canvas))

    ouvintes.append(funcao)


def deixar_de_observar_rolagem(canvas, funcao):
    try:
        getattr(canvas, "_ouvintes_rolagem", []).remove(funcao)
    except ValueError:
        pass


def notificar_rolagem(canvas):
    # Marca o instante: hover e autoplay esperam a rolagem acalmar.
    canvas._ultima_rolagem = time.monotonic()

    for funcao in list(getattr(canvas, "_ouvintes_rolagem", ())):
        try:
            funcao()
        except tk.TclError:
            pass


def restaurar_scroll(canvas, fracao):
    """Restaura a posição, limitada ao tamanho atual do conteúdo."""
    try:
        bbox = atualizar_scrollregion(canvas)
        if not bbox:
            canvas.yview_moveto(0)
            return

        total = max(bbox[3] - bbox[1], 0)
        visivel = canvas.winfo_height()
        limite = max(total - visivel, 0) / total if total else 0
        canvas.yview_moveto(max(0.0, min(fracao, limite)))
        notificar_rolagem(canvas)
    except tk.TclError:
        pass


def instalar_roda_local(janela):
    """
    Trata a roda somente nesta janela, sem bind_all/unbind_all.

    Procura o canvas vertical mais próximo na hierarquia do widget.
    Text e Listbox mantêm sua rolagem nativa.
    """
    def rolar(event):
        widget = event.widget

        try:
            if widget.winfo_toplevel() != janela:
                return
        except (tk.TclError, AttributeError):
            return

        atual = widget
        destino = None

        while atual is not None:
            if isinstance(atual, (tk.Text, tk.Listbox)):
                return

            if getattr(atual, "_rolagem_vertical", False):
                destino = atual
                break

            atual = getattr(atual, "master", None)

        if destino is None:
            return

        numero = getattr(event, "num", None)

        if numero == 4:
            unidades = -3
        elif numero == 5:
            unidades = 3
        else:
            delta = getattr(event, "delta", 0)
            if not delta:
                return

            if platform.system() == "Darwin":
                unidades = -int(delta)
            else:
                unidades = -int(delta / 120)

            if unidades == 0:
                unidades = -1 if delta > 0 else 1

        try:
            rolar_roda_suave(destino, unidades)
        except tk.TclError:
            return

        return "break"

    janela.bind("<MouseWheel>", rolar, add="+")
    janela.bind("<Button-4>", rolar, add="+")
    janela.bind("<Button-5>", rolar, add="+")


def vincular_layout_scroll(canvas, frame, janela_id=None):
    """
    Recalcula o scrollregion depois do processamento do layout.

    Usa after_idle para evitar update_idletasks recursivo dentro de
    eventos Configure.
    """
    estado = {"job": None}

    def finalizar():
        estado["job"] = None
        if widget_existe(canvas):
            atualizar_scrollregion(canvas)

    def agendar(event=None):
        if estado["job"] is None and widget_existe(canvas):
            estado["job"] = canvas.after_idle(finalizar)

    def ajustar(event):
        try:
            if janela_id is not None:
                canvas.itemconfigure(janela_id, width=event.width)
            agendar()
        except tk.TclError:
            pass

    def destruir(event):
        if event.widget is canvas:
            cancelar_job(canvas, estado["job"])
            estado["job"] = None

    frame.bind("<Configure>", agendar, add="+")
    canvas.bind("<Configure>", ajustar, add="+")
    canvas.bind("<Destroy>", destruir, add="+")
    agendar()


# ---------- Animação de rolagem ----------

def animar_scroll_pixels(
    canvas,
    pixels_totais,
    horizontal=False,
    passos=14,
    intervalo_ms=16
):
    if not pixels_totais or not widget_existe(canvas):
        return

    atributo_job = "_job_scroll_horizontal" if horizontal else "_job_scroll_vertical"
    cancelar_job(canvas, getattr(canvas, atributo_job, None))
    setattr(canvas, atributo_job, None)

    bbox = bbox_conteudo(canvas)
    if not bbox:
        return

    if horizontal:
        total = bbox[2] - bbox[0]
        visivel = canvas.winfo_width()
        inicial = canvas.xview()[0]
    else:
        total = bbox[3] - bbox[1]
        visivel = canvas.winfo_height()
        inicial = canvas.yview()[0]

    if total <= visivel or total <= 0:
        return

    # As frações de xview/yview usam o tamanho total do conteúdo.
    limite = max(total - visivel, 0) / total
    destino = max(0.0, min(inicial + pixels_totais / total, limite))
    passos = max(1, passos)

    def passo(i=1):
        setattr(canvas, atributo_job, None)

        if not widget_existe(canvas):
            return

        t = i / passos
        ease = 0.5 - 0.5 * math.cos(math.pi * t)
        valor = inicial + (destino - inicial) * ease

        try:
            if horizontal:
                canvas.xview_moveto(valor)
            else:
                canvas.yview_moveto(valor)
                notificar_rolagem(canvas)

            if i < passos:
                job = canvas.after(intervalo_ms, lambda: passo(i + 1))
                setattr(canvas, atributo_job, job)
        except tk.TclError:
            pass

    passo()


def rolar_roda_suave(canvas, unidades):
    """
    Rolagem da roda do mouse deslizando em vez de pular. Cada giro anda a
    mesma distância de antes (3 «unidades» do canvas); giros seguidos
    somam ao destino e a animação só acelera, sem recomeçar do zero.
    Com as animações desligadas, volta a pular direto.
    """
    if not CONFIG_ANIM.ativo():
        canvas.yview_scroll(unidades, "units")
        notificar_rolagem(canvas)
        return

    bbox = bbox_conteudo(canvas)

    if not bbox:
        return

    total = bbox[3] - bbox[1]
    visivel = canvas.winfo_height()

    if total <= visivel or total <= 0:
        return

    passo_px = float(canvas.cget("yscrollincrement") or 0)

    if passo_px <= 0:
        passo_px = visivel / 10       # o que o Tk usa como «unidade»

    limite = max(total - visivel, 0) / total
    atual = canvas.yview()[0]
    alvo = getattr(canvas, "_alvo_roda", None)
    animando = getattr(canvas, "_job_scroll_vertical", None) is not None

    base = alvo if (alvo is not None and animando) else atual
    alvo = max(0.0, min(base + unidades * passo_px / total, limite))
    canvas._alvo_roda = alvo

    if animando and getattr(canvas, "_roda_ativa", False):
        return        # o quadro em andamento já persegue o novo destino

    cancelar_job(canvas, getattr(canvas, "_job_scroll_vertical", None))
    canvas._job_scroll_vertical = None
    canvas._roda_ativa = True
    meio_pixel = 0.5 / total

    def quadro():
        canvas._job_scroll_vertical = None

        if not widget_existe(canvas):
            return

        destino = canvas._alvo_roda
        posicao = canvas.yview()[0]
        falta = destino - posicao

        try:
            if abs(falta) <= meio_pixel * 2:
                canvas.yview_moveto(destino)
                canvas._roda_ativa = False
                canvas._alvo_roda = None
                notificar_rolagem(canvas)
                return

            # Aproximação exponencial: rápida no começo, macia no fim.
            andar = falta * 0.35
            minimo = 1.0 / total

            if abs(andar) < minimo:
                andar = minimo if falta > 0 else -minimo

            canvas.yview_moveto(posicao + andar)
            notificar_rolagem(canvas)

            if canvas.yview()[0] == posicao:
                # Não andou (conteúdo encolheu no meio do caminho): para.
                canvas._roda_ativa = False
                canvas._alvo_roda = None
                return

            canvas._job_scroll_vertical = canvas.after(15, quadro)
        except tk.TclError:
            canvas._roda_ativa = False

    quadro()


# ---------- Codificação de arquivos/grupos ----------

def decodificar_arquivos_simples(texto):
    resultado = []

    for linha in (texto or "").split(SEPARADOR_LISTA):
        linha = linha.strip()

        if not linha or linha.startswith(MARCADOR_GRUPO):
            continue

        if SEPARADOR_ARQ in linha:
            rotulo, caminho = linha.split(SEPARADOR_ARQ, 1)
        else:
            rotulo, caminho = "Arquivo", linha

        resultado.append((rotulo.strip(), caminho.strip()))

    return resultado


def codificar_grupos(grupos):
    partes = []

    for nome_grupo, arquivos in grupos:
        partes.append(f"{MARCADOR_GRUPO}{nome_grupo or ''}")

        for rotulo, caminho in arquivos:
            partes.append(f"{rotulo}{SEPARADOR_ARQ}{caminho}")

    return SEPARADOR_LISTA.join(partes)


def decodificar_grupos(texto):
    if not texto:
        return []

    linhas = texto.split(SEPARADOR_LISTA)

    if not any(l.strip().startswith(MARCADOR_GRUPO) for l in linhas):
        return [[None, decodificar_arquivos_simples(texto)]]

    grupos = []
    nome_atual = None
    arquivos_atual = []
    iniciou = False

    for linha in linhas:
        linha = linha.strip()

        if not linha:
            continue

        if linha.startswith(MARCADOR_GRUPO):
            if iniciou:
                grupos.append([nome_atual, arquivos_atual])

            nome_atual = linha[len(MARCADOR_GRUPO):].strip() or None
            arquivos_atual = []
            iniciou = True
        else:
            if SEPARADOR_ARQ in linha:
                rotulo, caminho = linha.split(SEPARADOR_ARQ, 1)
            else:
                rotulo, caminho = "Arquivo", linha

            arquivos_atual.append((rotulo.strip(), caminho.strip()))

    if iniciou:
        grupos.append([nome_atual, arquivos_atual])

    return grupos


def contar_total_arquivos(texto_arquivos):
    return sum(len(arquivos) for _, arquivos in decodificar_grupos(texto_arquivos))


def decodificar_acessados(texto):
    return {
        linha.strip()
        for linha in (texto or "").split(SEPARADOR_LISTA)
        if linha.strip()
    }


def codificar_acessados(conjunto):
    return SEPARADOR_LISTA.join(sorted(conjunto))


# ---------- Acompanhamento (retomada, progresso, estado do usuário) ----------
#
# Dois conceitos separados, de propósito:
#   * ACESSADO  = histórico técnico: o app abriu o arquivo (coluna
#                 `acessados` + tabela `arquivos_progresso`). Nunca implica
#                 que o conteúdo foi assistido até o fim.
#   * ESTADO    = o que o usuário declara: estado do item (manual), «assistido»
#                 por arquivo e «drop». Só o usuário muda; abrir nunca conclui.

STATUS_NAO_INICIADO = "nao_iniciado"
STATUS_EM_ANDAMENTO = "em_andamento"
STATUS_CONCLUIDO = "concluido"
STATUS_ROTULOS = (
    (STATUS_NAO_INICIADO, "Não iniciado"),
    (STATUS_EM_ANDAMENTO, "Em andamento"),
    (STATUS_CONCLUIDO, "Concluído"),
)
STATUS_VALIDOS = {chave for chave, _ in STATUS_ROTULOS}
ORDEM_PROXIMO_CONFIGURADA = "configurada"
ORDEM_PROXIMO_NATURAL = "natural"


def sequencia_arquivos(grupos, ordem=ORDEM_PROXIMO_CONFIGURADA):
    """
    Lista plana [(idx_grupo, nome_grupo, rotulo, caminho)] na ordem em que o
    usuário percorre o item. `idx_grupo` é sempre o índice no item
    cadastrado (o mesmo usado pelos botões de pasta).

    «configurada»: a ordem gravada no item (a que o usuário organizou).
    «natural»: «Episódio 2» antes de «Episódio 10», pastas em ordem natural
    e o grupo sem nome por último.
    """
    indices = [
        (i, nome, arquivos) for i, (nome, arquivos) in enumerate(grupos)
        if arquivos
    ]

    if ordem == ORDEM_PROXIMO_NATURAL:
        indices.sort(key=lambda g: (g[1] is None, chave_natural(g[1] or "")))

    sequencia = []

    for i, nome, arquivos in indices:
        lista = list(arquivos)

        if ordem == ORDEM_PROXIMO_NATURAL:
            lista.sort(key=lambda a: chave_natural(a[0]))

        sequencia.extend((i, nome, rotulo, caminho) for rotulo, caminho in lista)

    return sequencia


def proximo_na_sequencia(sequencia, caminho_atual):
    """Entrada seguinte a `caminho_atual`; None se for a última ou ausente."""
    for n, entrada in enumerate(sequencia):
        if entrada[3] == caminho_atual:
            return sequencia[n + 1] if n + 1 < len(sequencia) else None

    return None


def calcular_progresso(grupos, acessados, assistidos=()):
    """
    Progresso = arquivos do item que foram abertos OU marcados como
    assistidos pelo usuário (só contam os que ainda existem no cadastro).
    """
    caminhos = [c for _, arquivos in grupos for _, c in arquivos]
    unicos = set(caminhos)
    abertos = unicos & set(acessados)
    marcados = unicos & set(assistidos)
    feitos = abertos | marcados
    total = len(caminhos)

    return {
        "total": total,
        "feitos": len(feitos),
        "abertos": len(abertos),
        "marcados": len(marcados),
        "pct": (len(feitos) / len(unicos) * 100) if unicos else 0.0,
        "completo": bool(unicos) and feitos == unicos,
    }


def status_efetivo(manual, progresso):
    """
    (status, automatico). O estado manual manda. Sem ele, só sugere
    «Não iniciado» ou «Em andamento»: NUNCA «Concluído» automaticamente.
    """
    if manual in STATUS_VALIDOS:
        return manual, False

    if progresso["feitos"] > 0:
        return STATUS_EM_ANDAMENTO, True

    return STATUS_NAO_INICIADO, True


def rotulo_status(status):
    return dict(STATUS_ROTULOS).get(status, "Não iniciado")


def formatar_data_acesso(iso):
    """«17/10/2026 22:10» a partir do ISO gravado; '' se vazio/inválido."""
    try:
        return datetime.fromisoformat(iso).strftime("%d/%m/%Y %H:%M")
    except (TypeError, ValueError):
        return ""


# ---------- Busca de sinopse ----------

# ---------- Preenchimento automático (Wikipédia + Wikidata) ----------

API_WIKIPEDIA = "https://pt.wikipedia.org/w/api.php"
API_WIKIDATA = "https://www.wikidata.org/w/api.php"
URL_RESUMO_WIKIPEDIA = "https://pt.wikipedia.org/api/rest_v1/page/summary/"
MAX_BYTES_CAPA = 8 * 1024 * 1024

# Palavras (sem acento) que costumam aparecer na descrição curta da
# Wikipédia para cada tipo. Servem para escolher a página certa.
TIPOS_CONHECIDOS = {
    "filme": ("filme", "longa", "cinema"),
    "serie": ("serie", "televisao", "minisserie", "telenovela"),
    "desenho": ("desenho", "animacao", "animado", "animada"),
    "anime": ("anime", "animacao"),
    "documentario": ("documentario",),
    "novela": ("novela", "telenovela"),
    "livro": ("livro", "romance", "obra", "conto", "literario"),
    "manga": ("manga", "quadrinho", "light novel"),
    "hq": ("quadrinho", "historia em quadrinhos", "grafico"),
    "album": ("album", "disco", "ep", "single"),
    "musica": ("cancao", "musica", "single"),
    "jogo": ("jogo", "videogame"),
}

ALIAS_TIPO = {
    "filmes": "filme", "series": "serie", "seriado": "serie",
    "seriados": "serie", "desenhos": "desenho", "animacao": "desenho",
    "animacoes": "desenho", "animes": "anime",
    "documentarios": "documentario", "novelas": "novela",
    "livros": "livro", "romance": "livro", "romances": "livro",
    "mangas": "manga", "quadrinhos": "hq", "hqs": "hq", "comic": "hq",
    "gibi": "hq", "albuns": "album", "albums": "album", "disco": "album",
    "discos": "album", "musicas": "musica", "cancao": "musica",
    "single": "musica", "jogos": "jogo", "game": "jogo",
    "videogame": "jogo",
}

PERFIL_POR_TIPO = {
    "livro": "livro", "manga": "livro", "hq": "livro",
    "album": "musica", "musica": "musica",
}

# Propriedades do Wikidata usadas em cada perfil.
#   P136 gênero | P161 elenco | P725 dublador | P57 diretor | P170 criador
#   P272 produtora | P50 autor | P110 ilustrador | P674 personagens
#   P123 editora | P175 intérprete | P162 produtor | P264 gravadora
PERFIS_PROPRIEDADES = {
    "audiovisual": {
        "genero": ("P136",), "elenco": ("P161", "P725"),
        "diretor": ("P57", "P170"), "estudio": ("P272",),
        "palavras": ("P921", "P840", "P2408"),
    },
    "livro": {
        "genero": ("P136",), "elenco": ("P674",),
        "diretor": ("P50", "P110"), "estudio": ("P123",),
        "palavras": ("P921", "P840", "P2408"),
    },
    "musica": {
        "genero": ("P136",), "elenco": ("P175",),
        "diretor": ("P162",), "estudio": ("P264",),
        "palavras": ("P921", "P495"),
    },
}


@functools.lru_cache(maxsize=65536)
def _normalizar_texto(texto):
    texto = unicodedata.normalize("NFKD", texto)
    texto = "".join(c for c in texto if not unicodedata.combining(c))
    return " ".join(texto.casefold().split())


def normalizar_texto(texto):
    """
    Minúsculas, sem acentos e com espaços normalizados. Guarda o resultado:
    cada troca de tela normaliza os textos do catálogo inteiro e quase
    sempre são os mesmos (era ~60 ms por troca com 1.500 itens).
    """
    if not texto:
        return ""

    if not isinstance(texto, str):
        texto = str(texto)

    return _normalizar_texto(texto)


def separar_ano(nome):
    """'Divergente (2014)' -> ('Divergente', 2014)."""
    nome = (nome or "").strip()
    achado = re.search(r"\s*[\(\[]\s*((?:19|20)\d{2})\s*[\)\]]\s*$", nome)

    if achado:
        return nome[:achado.start()].strip(), int(achado.group(1))

    return nome, None


def chaves_do_tipo(tipo):
    """'Série de anime' -> ['serie', 'anime'] (tipos conhecidos citados)."""
    chaves = []

    for palavra in re.findall(r"\w+", normalizar_texto(tipo)):
        chave = ALIAS_TIPO.get(palavra, palavra)

        if chave in TIPOS_CONHECIDOS and chave not in chaves:
            chaves.append(chave)

    return chaves


def eh_tipo_anime(tipo):
    return "anime" in chaves_do_tipo(tipo)


# Tipos de filme/TV: neles, a página de um mangá ou livro de mesmo nome
# não serve (não tem diretor nem elenco).
TIPOS_AUDIOVISUAIS = {"filme", "serie", "desenho", "anime", "documentario",
                      "novela"}
TERMOS_OBRA_ESCRITA = ("manga", "light novel", "livro", "personagem",
                       "quadrinhos", "webtoon")
TERMOS_OBRA_FILMADA = ("anime", "filme", "televisao", "animacao", "longa")


def analisar_tipo(tipo):
    """-> (perfil, palavras que devem aparecer na descrição da página)."""
    palavras = re.findall(r"\w+", normalizar_texto(tipo))
    chaves = chaves_do_tipo(tipo)

    if not chaves:
        return "audiovisual", {p for p in palavras if len(p) > 3}

    descricao = set()

    for chave in chaves:
        descricao.update(TIPOS_CONHECIDOS[chave])

    perfil = next(
        (PERFIL_POR_TIPO[c] for c in chaves if c in PERFIL_POR_TIPO),
        "audiovisual"
    )
    return perfil, descricao


def nome_arquivo_seguro(nome):
    base = re.sub(r"[^a-z0-9]+", "_", normalizar_texto(nome)).strip("_")
    return base[:40] or "item"


def _requisitar(url, timeout=12, limite=None, tentativas=3):
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})

    for tentativa in range(tentativas):
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resposta:
                if limite is None:
                    return resposta.read()

                return resposta.read(limite + 1)
        except urllib.error.HTTPError as erro:
            # 429/503: a fonte pediu calma; espera um pouco e tenta de novo.
            if erro.code not in (429, 503) or tentativa == tentativas - 1:
                raise

            try:
                espera = float(erro.headers.get("Retry-After") or 0)
            except ValueError:
                espera = 0

            time.sleep(min(6.0, max(espera, 1.5 * (tentativa + 1))))


def baixar_json(url, timeout=12):
    return json.loads(_requisitar(url, timeout).decode("utf-8"))


def _contem_termo(texto_norm, palavras, termo):
    if " " in termo:
        return termo in texto_norm

    return termo in palavras or termo + "s" in palavras


def pontuar_candidato(candidato, nome, tipo, ano):
    """Quanto maior, mais provável de ser a página certa."""
    if candidato.get("desambiguacao"):
        return -99.0

    titulo_completo = normalizar_texto(candidato.get("titulo", ""))
    titulo = normalizar_texto(
        re.sub(r"\s*\([^)]*\)\s*$", "", candidato.get("titulo", ""))
    )
    alvo = normalizar_texto(nome)
    descricao = normalizar_texto(candidato.get("descricao", ""))
    palavras = set(re.findall(r"\w+", f"{descricao} {titulo_completo}"))
    texto = f"{descricao} {titulo_completo}"

    pontos = 0.0

    if titulo == alvo:
        pontos += 2
    elif alvo and alvo in titulo:
        pontos += 1

    if (tipo or "").strip():
        _, termos = analisar_tipo(tipo)

        if any(_contem_termo(texto, palavras, t) for t in termos):
            pontos += 3

        # Buscando anime/série/filme, a página do mangá ou do livro
        # («Death Note: série de mangá») não tem diretor nem elenco.
        if (
            TIPOS_AUDIOVISUAIS & set(chaves_do_tipo(tipo))
            and any(_contem_termo(texto, palavras, t)
                    for t in TERMOS_OBRA_ESCRITA)
            and not any(_contem_termo(texto, palavras, t)
                        for t in TERMOS_OBRA_FILMADA)
        ):
            pontos -= 4

    if ano and str(ano) in texto:
        pontos += 2

    if titulo.startswith("lista de"):
        pontos -= 3

    # Desempate: a ordem de relevância da própria busca.
    return pontos - 0.1 * (candidato.get("indice", 1) - 1)


def _consultar_candidatos(consulta, limite=6):
    url = API_WIKIPEDIA + "?" + urllib.parse.urlencode({
        "action": "query", "format": "json", "formatversion": 2,
        "generator": "search", "gsrsearch": consulta,
        "gsrnamespace": 0, "gsrlimit": limite,
        "prop": "pageprops|pageimages|description",
        "ppprop": "wikibase_item|disambiguation",
        # pilicense=any: pôsteres costumam ser imagens "não livres".
        "piprop": "thumbnail", "pithumbsize": 600, "pilicense": "any",
    })

    paginas = baixar_json(url).get("query", {}).get("pages", [])

    if isinstance(paginas, dict):
        paginas = list(paginas.values())

    candidatos = []

    for pagina in paginas:
        props = pagina.get("pageprops") or {}
        candidatos.append({
            "titulo": pagina.get("title", ""),
            "descricao": pagina.get("description") or "",
            "qid": props.get("wikibase_item"),
            "desambiguacao": "disambiguation" in props,
            "capa_url": (pagina.get("thumbnail") or {}).get("source"),
            "indice": pagina.get("index", 99),
        })

    return candidatos


def buscar_candidatos(nome, tipo=""):
    """Até 5 páginas candidatas, da mais provável para a menos provável."""
    base, ano = separar_ano(nome)
    base = base or (nome or "").strip()

    if not base:
        return []

    sufixo = [str(ano)] if ano else []
    consultas = []

    if (tipo or "").strip():
        consultas.append(" ".join([base, tipo.strip()] + sufixo))

    consultas.append(" ".join([base] + sufixo))

    vistos = {}

    for consulta in dict.fromkeys(consultas):
        for cand in _consultar_candidatos(consulta):
            if (
                cand["titulo"]
                and not cand["desambiguacao"]
                and cand["titulo"] not in vistos
            ):
                vistos[cand["titulo"]] = cand

    for cand in vistos.values():
        cand["pontos"] = pontuar_candidato(cand, base, tipo, ano)

    ordenados = sorted(vistos.values(), key=lambda c: -c["pontos"])
    return ordenados[:5]


def escolher_automatico(candidatos):
    """O candidato, se houver confiança suficiente; senão None (perguntar)."""
    if not candidatos:
        return None

    melhor = candidatos[0]
    segundo = candidatos[1]["pontos"] if len(candidatos) > 1 else None

    if segundo is None:
        return melhor if melhor["pontos"] >= 2 else None

    if melhor["pontos"] >= 3 and melhor["pontos"] - segundo >= 2:
        return melhor

    return None


def ids_de_propriedades(claims, propriedades, limite):
    """IDs de itens do Wikidata da primeira propriedade que tiver valores."""
    for prop in propriedades:
        entradas = claims.get(prop) or []
        preferidas = [e for e in entradas if e.get("rank") == "preferred"]
        usar = preferidas or [e for e in entradas if e.get("rank") != "deprecated"]
        ids = []

        for entrada in usar:
            snak = entrada.get("mainsnak") or {}

            if snak.get("snaktype") != "value":
                continue

            valor = (snak.get("datavalue") or {}).get("value")

            if isinstance(valor, dict) and valor.get("id"):
                ids.append(valor["id"])

        if ids:
            return list(dict.fromkeys(ids))[:limite]

    return []


def rotulos_wikidata(ids, idiomas=("pt-br", "pt", "en")):
    """{id: rótulo em pt-br/pt/en}. Itens sem rótulo ficam de fora."""
    rotulos = {}

    for i in range(0, len(ids), 50):
        url = API_WIKIDATA + "?" + urllib.parse.urlencode({
            "action": "wbgetentities", "format": "json",
            "ids": "|".join(ids[i:i + 50]), "props": "labels",
            "languages": "|".join(idiomas),
            **({"languagefallback": 1} if "en" in idiomas else {}),
        })

        for qid, entidade in baixar_json(url).get("entities", {}).items():
            labels = entidade.get("labels") or {}

            for idioma in idiomas:
                valor = (labels.get(idioma) or {}).get("value")

                if valor:
                    rotulos[qid] = valor
                    break

    return rotulos


# Assuntos de catálogo que não ajudam a achar nada.
PALAVRAS_CHAVE_GENERICAS = {
    "general", "geral", "fiction", "ficcao", "nonfiction", "history and criticism",
    "criticism and interpretation", "open library staff picks", "accessible book",
    "protected daisy", "in library", "lending library", "large type books",
    "juvenile literature", "juvenile fiction", "readers", "translations",
}


def limpar_palavras_chave(palavras, generos=(), limite=None):
    """
    Palavras-chave sem repetição, sem as que já são gêneros e sem rótulos
    longos demais (frases inteiras não servem como tag).
    """
    limite = limite or MAX_PALAVRAS_CHAVE_AUTO
    vistos = {normalizar_texto(g) for g in generos}
    resultado = []

    for palavra in palavras:
        palavra = _limpar_rotulo(palavra)
        chave = normalizar_texto(palavra)

        if (
            not palavra or chave in vistos or len(palavra) > 40
            or "/" in palavra or chave in PALAVRAS_CHAVE_GENERICAS
            or re.fullmatch(r"[\d\s.,wW-]+", palavra)
        ):
            continue

        vistos.add(chave)
        resultado.append(palavra[:1].upper() + palavra[1:])

        if len(resultado) >= limite:
            break

    return resultado


def _limpar_rotulo(rotulo):
    # Vírgula separa tags no app: "Robert Downey, Jr." viraria duas.
    return re.sub(r"\s*,\s*", " ", rotulo or "").strip()


def _imagem_valida(conteudo):
    if not conteudo or len(conteudo) > MAX_BYTES_CAPA:
        return False

    if not PIL_DISPONIVEL:
        return len(conteudo) > 500

    try:
        with Image.open(io.BytesIO(conteudo)) as imagem:
            imagem.verify()
        return True
    except Exception:
        return False


def _extensao_imagem(url):
    ext = os.path.splitext(urllib.parse.urlparse(url or "").path)[1].lower()
    return ext if ext in (".jpg", ".jpeg", ".png", ".gif", ".webp") else ".jpg"


def coletar_dados_candidato(candidato, tipo="", somente_sinopse=False):
    """
    Sinopse, capa, gêneros, elenco, diretor e estúdio de uma página.
    Com somente_sinopse, pula o Wikidata e o download da capa.
    """
    perfil, _ = analisar_tipo(tipo)
    props = PERFIS_PROPRIEDADES[perfil]

    dados = {
        "titulo": candidato.get("titulo", ""),
        "sinopse": "", "generos": [], "participantes": [],
        "diretor": [], "estudio": [], "palavras_chave": [],
        "capa_bytes": None, "capa_ext": ".jpg", "erros": [],
    }

    resumo = {}

    try:
        titulo_url = urllib.parse.quote(
            candidato["titulo"].replace(" ", "_"), safe=""
        )
        resumo = baixar_json(URL_RESUMO_WIKIPEDIA + titulo_url)
        dados["sinopse"] = (resumo.get("extract") or "").strip()
    except Exception as erro:
        dados["erros"].append(f"sinopse: {erro}")

    if somente_sinopse:
        return dados

    qid = candidato.get("qid") or resumo.get("wikibase_item")

    if qid:
        try:
            url = API_WIKIDATA + "?" + urllib.parse.urlencode({
                "action": "wbgetentities", "format": "json",
                "ids": qid, "props": "claims",
            })
            claims = (
                baixar_json(url).get("entities", {}).get(qid, {})
                .get("claims", {})
            )

            # Pega alguns IDs a mais: nem todo item tem rótulo.
            ids = {
                "generos": ids_de_propriedades(
                    claims, props["genero"], MAX_GENEROS_AUTO + 3
                ),
                "participantes": ids_de_propriedades(
                    claims, props["elenco"], MAX_PARTICIPANTES_AUTO + 5
                ),
                "diretor": ids_de_propriedades(
                    claims, props["diretor"], MAX_DIRETORES_AUTO + 2
                ),
                "estudio": ids_de_propriedades(
                    claims, props["estudio"], MAX_ESTUDIOS_AUTO + 2
                ),
                "palavras_chave": ids_de_propriedades(
                    claims, props["palavras"], MAX_PALAVRAS_CHAVE_AUTO + 4
                ),
            }
            limites = {
                "generos": MAX_GENEROS_AUTO,
                "participantes": MAX_PARTICIPANTES_AUTO,
                "diretor": MAX_DIRETORES_AUTO,
                "estudio": MAX_ESTUDIOS_AUTO,
                "palavras_chave": MAX_PALAVRAS_CHAVE_AUTO,
            }

            todos = list(dict.fromkeys(i for lista in ids.values() for i in lista))
            rotulos = rotulos_wikidata(todos) if todos else {}

            # Gêneros e palavras-chave só em português: sem rótulo em pt,
            # o inglês («Thriller television series») fica de fora.
            temas = ids["generos"] + ids["palavras_chave"]
            em_pt = rotulos_wikidata(temas, ("pt-br", "pt")) if temas else {}

            for item_id in temas:
                rotulos[item_id] = em_pt.get(item_id, "")

            for campo, lista in ids.items():
                nomes = []

                for item_id in lista:
                    nome = _limpar_rotulo(rotulos.get(item_id, ""))

                    if campo in ("generos", "palavras_chave"):
                        nome = nome[:1].upper() + nome[1:]

                    if nome and nome.casefold() not in {n.casefold() for n in nomes}:
                        nomes.append(nome)

                dados[campo] = nomes[:limites[campo]]
        except Exception as erro:
            dados["erros"].append(f"wikidata: {erro}")

    dados["palavras_chave"] = limpar_palavras_chave(
        dados["palavras_chave"], dados["generos"])

    capa_url = (
        candidato.get("capa_url")
        or (resumo.get("originalimage") or {}).get("source")
        or (resumo.get("thumbnail") or {}).get("source")
    )

    if capa_url:
        try:
            conteudo = _requisitar(capa_url, 20, MAX_BYTES_CAPA)

            if _imagem_valida(conteudo):
                dados["capa_bytes"] = conteudo
                dados["capa_ext"] = _extensao_imagem(capa_url)
        except Exception as erro:
            dados["erros"].append(f"capa: {erro}")

    return dados


def trabalho_coleta(fila, candidato, tipo, somente_sinopse=False,
                    chaves=None):
    """Roda numa thread: nunca mexe no Tk, só escreve na fila."""
    try:
        if candidato.get("fonte") in (None, FONTE_WIKIPEDIA):
            dados = coletar_dados_candidato(candidato, tipo, somente_sinopse)
        else:
            dados = detalhar_candidato(candidato, tipo, chaves)

        fila.put(("dados", dados))
    except Exception as erro:
        fila.put(("erro", erro))


def mensagem_de_erro(erro):
    if isinstance(erro, OSError):
        return "sem conexão com a internet ou serviço indisponível."

    return str(erro) or erro.__class__.__name__


# ---------- Metadados de várias fontes ----------
# Cada fonte tem duas funções: buscar (candidatos) e detalhar (dados).
# Chaves de API NUNCA ficam no código. Ordem do TMDB: variável de ambiente
# TMDB_API_KEY, depois a chave que o usuário informa na janela de pesquisa
# (guardada no banco local, em texto simples) e, por último, a chave
# embutida pelo build do .exe (módulo _chave_tmdb_embutida, gerado no
# GitHub Actions a partir do secret TMDB_KEY). Sem chave a fonte é
# apenas ignorada, com aviso.

FONTE_WIKIPEDIA = "wikipedia"
FONTE_TMDB = "tmdb"
FONTE_OPENLIBRARY = "openlibrary"
FONTES_METADADOS = (
    (FONTE_WIKIPEDIA, "Wikipédia / Wikidata"),
    (FONTE_TMDB, "TMDB (filmes, séries e animes)"),
    (FONTE_OPENLIBRARY, "Open Library (livros)"),
)
API_TMDB = "https://api.themoviedb.org/3"
IMG_TMDB = "https://image.tmdb.org/t/p/w500"
API_OPENLIBRARY = "https://openlibrary.org"
IMG_OPENLIBRARY = "https://covers.openlibrary.org/b/id/"
CAMPOS_METADADOS = (
    ("sinopse", "Sinopse", None),
    ("generos", "Gêneros", MAX_GENEROS_AUTO),
    ("participantes", "Participantes", MAX_PARTICIPANTES_AUTO),
    ("diretor", "Diretor / autor", MAX_DIRETORES_AUTO),
    ("estudio", "Estúdio / editora", MAX_ESTUDIOS_AUTO),
    ("palavras_chave", "Palavras-chave", MAX_PALAVRAS_CHAVE_AUTO),
    ("capa", "Capa", None),
)


class ErroFonte(Exception):
    """Falha de uma fonte (sem chave, sem rede, resposta inválida)."""


def _dados_vazios(titulo=""):
    return {
        "titulo": titulo, "sinopse": "", "generos": [], "participantes": [],
        "diretor": [], "estudio": [], "palavras_chave": [],
        "capa_bytes": None, "capa_ext": ".jpg", "erros": [],
    }


def _baixar_capa(url, dados):
    if not url:
        return

    try:
        conteudo = _requisitar(url, 20, MAX_BYTES_CAPA)

        if _imagem_valida(conteudo):
            dados["capa_bytes"] = conteudo
            dados["capa_ext"] = _extensao_imagem(url)
        else:
            dados["erros"].append("capa: imagem inválida ou grande demais")
    except Exception as erro:
        dados["erros"].append(f"capa: {erro}")


def _ano_de(texto):
    achado = re.search(r"(1[89]\d{2}|20\d{2})", texto or "")
    return int(achado.group(1)) if achado else None


def _buscar_wikipedia(nome, tipo, chaves):
    resultado = []

    for cand in buscar_candidatos(nome, tipo):
        cand = dict(cand)
        cand.update(
            fonte=FONTE_WIKIPEDIA, ano=_ano_de(cand.get("descricao", ""))
        )
        resultado.append(cand)

    return resultado


def _detalhar_wikipedia(cand, tipo, chaves):
    return coletar_dados_candidato(cand, tipo)


def _tmdb_url(caminho, chaves, **params):
    chave = (chaves or {}).get(FONTE_TMDB) or ""

    if not chave:
        raise ErroFonte(
            "TMDB: falta a chave (Dados → 🔑 Chave do TMDB)."
        )

    params["api_key"] = chave
    params.setdefault("language", "pt-BR")
    return f"{API_TMDB}{caminho}?" + urllib.parse.urlencode(params)


def _buscar_tmdb(nome, tipo, chaves):
    base, ano = separar_ano(nome)
    dados = baixar_json(_tmdb_url(
        "/search/multi", chaves, query=base or nome, include_adult="false"
    ))
    resultado = []

    for r in dados.get("results", []):
        if r.get("media_type") not in ("movie", "tv"):
            continue

        data = r.get("release_date") or r.get("first_air_date") or ""
        resultado.append({
            "fonte": FONTE_TMDB, "id": r["id"],
            "media_type": r["media_type"],
            "titulo": r.get("title") or r.get("name") or "",
            "titulo_original": r.get("original_title")
            or r.get("original_name") or "",
            "idioma": r.get("original_language") or "",
            "generos_ids": r.get("genre_ids") or [],
            "indice": len(resultado) + 1,
            "ano": _ano_de(data), "descricao": (r.get("overview") or "")[:160],
            "capa_url": (IMG_TMDB + r["poster_path"]) if r.get("poster_path")
            else None,
            "pontos": 1.0 + (2 if ano and _ano_de(data) == ano else 0),
        })

    return resultado[:8]


GENERO_ANIMACAO_TMDB = 16


def eh_anime_tmdb(cand):
    """Resultado do TMDB que é animação japonesa."""
    return (
        cand.get("fonte") == FONTE_TMDB and cand.get("idioma") == "ja"
        and GENERO_ANIMACAO_TMDB in (cand.get("generos_ids") or [])
    )


def pontuar_tmdb(cand, nome, tipo, ano):
    """Mesma régua de pontuar_candidato, para resultados do TMDB."""
    alvo = normalizar_texto(nome)
    titulos = [normalizar_texto(cand.get("titulo", "")),
               normalizar_texto(cand.get("titulo_original", ""))]
    pontos = 1.0  # é sempre um filme ou série de verdade

    if alvo and alvo in titulos:
        pontos += 2
    elif alvo and any(alvo in t for t in titulos if t):
        pontos += 1

    if ano and cand.get("ano") == ano:
        pontos += 2

    chaves = chaves_do_tipo(tipo)

    if "anime" in chaves:
        pontos += 3 if eh_anime_tmdb(cand) else -2
    elif {"serie", "novela"} & set(chaves):
        pontos += 1 if cand.get("media_type") == "tv" else 0
    elif "filme" in chaves:
        pontos += 1 if cand.get("media_type") == "movie" else 0

    return pontos - 0.1 * (cand.get("indice", 1) - 1)


def buscar_tmdb_pontuado(nome, tipo, chaves):
    """Candidatos do TMDB já pontuados, do mais provável ao menos provável."""
    base, ano = separar_ano(nome)
    candidatos = _buscar_tmdb(nome, tipo, chaves)

    for cand in candidatos:
        cand["pontos"] = pontuar_tmdb(cand, base or nome, tipo, ano)

    return sorted(candidatos, key=lambda c: -c["pontos"])[:5]


# ---------- Busca automática no TMDB (cadastro) ----------
# Filme, série, anime etc. buscam no TMDB sozinhos assim que o nome é
# digitado; só os campos vazios são preenchidos e dá para trocar pela
# segunda ou terceira opção com um clique.

ESPERA_BUSCA_TMDB_MS = 1000     # espera o usuário parar de digitar o nome
MAX_OPCOES_TMDB_AUTO = 3
MIN_PONTOS_TMDB_AUTO = 2.0      # ao menos parte do título bate
CAMPOS_TEXTO_AUTO = (
    ("generos", "var_generos", MAX_GENEROS_AUTO),
    ("participantes", "var_participantes", MAX_PARTICIPANTES_AUTO),
    ("diretor", "var_diretor", MAX_DIRETORES_AUTO),
    ("estudio", "var_estudio", MAX_ESTUDIOS_AUTO),
    ("palavras_chave", "var_palavras", MAX_PALAVRAS_CHAVE_AUTO),
)


def tipo_aceita_tmdb(tipo, tem_videos=False):
    """
    Filme, série, anime, desenho, documentário e novela buscam no TMDB.
    Sem tipo conhecido, decide pelos arquivos: vídeos também buscam.
    """
    chaves = chaves_do_tipo(tipo)

    if chaves:
        return any(c in TIPOS_AUDIOVISUAIS for c in chaves)

    return bool(tem_videos)


def grupos_tem_videos(grupos):
    """True se a maior parte dos arquivos do item são vídeos."""
    caminhos = [c for _, arquivos in grupos or [] for _, c in arquivos]

    if not caminhos:
        return False

    videos = sum(1 for c in caminhos
                 if categoria_do_arquivo(os.path.basename(c)) == "Vídeos")
    return videos * 2 >= len(caminhos)


def tipo_do_resultado_tmdb(cand):
    """Tipo sugerido para o campo «O que é?» quando ele está vazio."""
    if eh_anime_tmdb(cand):
        return "Anime"

    return "Série" if cand.get("media_type") == "tv" else "Filme"


def busca_tmdb_automatica(nome, tipo, chaves, cancelamento=None):
    """
    Roda numa thread. -> (opções até 3 com «miniatura» e «porcentagem»,
    dados detalhados da primeira ou None se não houver confiança).
    Levanta ErroFonte sem chave e OSError sem rede.
    """
    if not (chaves or {}).get(FONTE_TMDB):
        raise ErroFonte("sem chave do TMDB")

    opcoes = [c for c in buscar_tmdb_pontuado(nome, tipo, chaves)
              ][:MAX_OPCOES_TMDB_AUTO]

    for opcao in opcoes:
        opcao["porcentagem"] = pontos_para_porcentagem(opcao.get("pontos"))
        opcao["miniatura"] = None

        if cancelamento is not None and cancelamento.is_set():
            return [], None

        if opcao.get("capa_url"):
            try:
                conteudo = _requisitar(opcao["capa_url"], 15, MAX_BYTES_CAPA)

                if _imagem_valida(conteudo):
                    opcao["miniatura"] = conteudo
            except Exception:
                pass

    if not opcoes or opcoes[0].get("pontos", 0) < MIN_PONTOS_TMDB_AUTO:
        return opcoes, None

    if cancelamento is not None and cancelamento.is_set():
        return [], None

    return opcoes, detalhar_candidato(opcoes[0], tipo, chaves)


def _diretores_tmdb(creditos):
    """
    Diretores. Em séries (aggregate_credits) cada pessoa tem vários
    trabalhos: «Series Director» vem primeiro, depois quem dirigiu mais
    episódios.
    """
    achados = []

    for p in creditos.get("crew", []):
        if not p.get("name"):
            continue

        if "jobs" in p:
            trabalhos = {j.get("job"): j.get("episode_count") or 0
                         for j in p.get("jobs") or []}
            if "Series Director" in trabalhos:
                achados.append((0, -trabalhos["Series Director"], p))
            elif "Director" in trabalhos:
                achados.append((1, -trabalhos["Director"], p))
        elif p.get("job") == "Director":
            achados.append((0, 0, p))

    achados.sort(key=lambda a: a[:2])

    # Com diretor-chefe, só ele(s); senão, os que dirigiram mais episódios.
    if achados and achados[0][0] == 0:
        achados = [a for a in achados if a[0] == 0]

    return [a[2] for a in achados[:MAX_DIRETORES_AUTO]]


_NOMES_LATINOS_TMDB = {}


def _tem_escrita_asiatica(texto):
    return any(ord(c) >= 0x2E80 for c in texto or "")


def _eh_grafia_latina(texto):
    letras = [c for c in texto or "" if c.isalpha()]
    return bool(letras) and all(ord(c) < 0x250 for c in letras)


def _nome_latino_tmdb(pessoa, chaves):
    """
    Muita gente da equipe japonesa vem só em kanji. Procura a grafia
    ocidental nos «também conhecido como» da pessoa; sem ela, fica o
    nome original.
    """
    nome = pessoa.get("name") or ""

    if not _tem_escrita_asiatica(nome) or not pessoa.get("id"):
        return nome

    if pessoa["id"] not in _NOMES_LATINOS_TMDB:
        latino = nome

        try:
            dados = baixar_json(_tmdb_url(
                f"/person/{pessoa['id']}", chaves, language="en-US"))

            achado = next(
                (o.strip() for o in dados.get("also_known_as") or []
                 if _eh_grafia_latina(o)), None)

            if achado is None:
                # Sem apelido latino: tenta o nome cadastrado em inglês.
                traducoes = baixar_json(_tmdb_url(
                    f"/person/{pessoa['id']}/translations", chaves,
                    language="en-US")).get("translations") or []
                achado = next(
                    ((t.get("data") or {}).get("name", "").strip()
                     for t in traducoes
                     if t.get("iso_639_1") in ("en", "pt", "es", "fr")
                     and _eh_grafia_latina((t.get("data") or {}).get("name"))),
                    None)

            latino = achado or nome
        except Exception:
            pass

        _NOMES_LATINOS_TMDB[pessoa["id"]] = latino

    return _NOMES_LATINOS_TMDB[pessoa["id"]]


# Gêneros de série que o TMDB não traduz para o português.
GENEROS_TMDB_PT = {
    "action & adventure": "Ação e aventura", "sci-fi & fantasy":
    "Ficção científica e fantasia", "war & politics": "Guerra e política",
    "kids": "Infantil", "news": "Notícias", "reality": "Reality show",
    "soap": "Novela", "talk": "Talk show", "action": "Ação",
    "adventure": "Aventura", "animation": "Animação", "comedy": "Comédia",
    "crime": "Crime", "documentary": "Documentário", "drama": "Drama",
    "family": "Família", "fantasy": "Fantasia", "history": "História",
    "horror": "Terror", "music": "Música", "mystery": "Mistério",
    "romance": "Romance", "science fiction": "Ficção científica",
    "thriller": "Suspense", "war": "Guerra", "western": "Faroeste",
    "tv movie": "Filme para TV",
}

# Palavras-chave do TMDB (que só existem em inglês) mais comuns.
# O que não estiver aqui é descartado, para nada entrar em inglês.
PALAVRAS_TMDB_PT = {
    # origem da obra
    "based on manga": "Baseado em mangá", "based on novel or book":
    "Baseado em livro", "based on novel": "Baseado em livro",
    "based on comic": "Baseado em quadrinhos", "based on light novel":
    "Baseado em light novel", "based on video game": "Baseado em videogame",
    "based on true story": "Baseado em fatos reais", "based on a true story":
    "Baseado em fatos reais", "based on play or musical": "Baseado em peça",
    "based on young adult novel": "Baseado em livro juvenil",
    "based on short story": "Baseado em conto", "based on tv series":
    "Baseado em série", "based on anime": "Baseado em anime",
    "based on web manga": "Baseado em mangá", "based on webcomic or webtoon":
    "Baseado em webtoon", "based on fairy tale": "Baseado em conto de fadas",
    "based on children's book": "Baseado em livro infantil",
    "biography": "Biografia", "remake": "Remake", "sequel": "Sequência",
    "prequel": "Prequela", "reboot": "Reboot", "spin off": "Spin-off",
    "duringcreditsstinger": "Cena pós-créditos", "aftercreditsstinger":
    "Cena pós-créditos",
    # anime e gêneros de nicho
    "anime": "Anime", "shounen": "Shōnen", "shonen": "Shōnen", "shoujo":
    "Shōjo", "shojo": "Shōjo", "seinen": "Seinen", "josei": "Josei",
    "isekai": "Isekai", "mecha": "Mecha", "magical girl": "Garota mágica",
    "slice of life": "Cotidiano", "harem": "Harém", "samurai": "Samurai",
    "ninja": "Ninja", "yakuza": "Yakuza", "superhero": "Super-herói",
    "super power": "Superpoderes", "superpower": "Superpoderes",
    "martial arts": "Artes marciais", "kung fu": "Kung fu", "sports":
    "Esporte", "school": "Escola", "high school": "Ensino médio",
    "school life": "Vida escolar", "coming of age": "Amadurecimento",
    "dystopia": "Distopia", "post-apocalyptic future": "Pós-apocalipse",
    "post-apocalyptic": "Pós-apocalipse", "cyberpunk": "Cyberpunk",
    "steampunk": "Steampunk", "space opera": "Ópera espacial",
    "time travel": "Viagem no tempo", "parallel world": "Mundo paralelo",
    "alternate history": "História alternativa", "virtual reality":
    "Realidade virtual", "artificial intelligence (a.i.)":
    "Inteligência artificial", "artificial intelligence":
    "Inteligência artificial", "robot": "Robô", "android": "Androide",
    "cyborg": "Ciborgue", "alien": "Alienígena", "alien invasion":
    "Invasão alienígena", "outer space": "Espaço sideral", "space":
    "Espaço", "spaceship": "Nave espacial", "space travel":
    "Viagem espacial", "planet": "Planeta", "mars": "Marte",
    "astronaut": "Astronauta",
    # fantasia e sobrenatural
    "magic": "Magia", "witch": "Bruxa", "wizard": "Mago", "sorcerer":
    "Feiticeiro", "dragon": "Dragão", "demon": "Demônio", "devil": "Diabo",
    "angel": "Anjo", "god": "Deus", "gods": "Deuses", "mythology":
    "Mitologia", "greek mythology": "Mitologia grega", "norse mythology":
    "Mitologia nórdica", "ghost": "Fantasma", "spirit": "Espírito",
    "supernatural": "Sobrenatural", "supernatural power":
    "Poder sobrenatural", "vampire": "Vampiro", "werewolf": "Lobisomem",
    "zombie": "Zumbi", "monster": "Monstro", "giant monster":
    "Monstro gigante", "kaiju": "Kaiju", "curse": "Maldição", "elves":
    "Elfos", "elf": "Elfo", "dwarf": "Anão", "fairy": "Fada", "fairy tale":
    "Conto de fadas", "sword and sorcery": "Espada e feitiçaria",
    "high fantasy": "Alta fantasia", "dark fantasy": "Fantasia sombria",
    "medieval": "Medieval", "middle ages": "Idade Média", "knight":
    "Cavaleiro", "castle": "Castelo", "kingdom": "Reino", "king": "Rei",
    "queen": "Rainha", "prince": "Príncipe", "princess": "Princesa",
    "royalty": "Realeza", "royal family": "Família real", "succession":
    "Sucessão", "throne": "Trono", "empire": "Império", "emperor":
    "Imperador", "quest": "Jornada", "journey": "Jornada", "adventurer":
    "Aventureiro", "hero": "Herói", "villain": "Vilão", "sword": "Espada",
    "shinigami": "Shinigami", "death": "Morte", "afterlife": "Vida após a morte",
    "reincarnation": "Reencarnação", "immortality": "Imortalidade",
    "prophecy": "Profecia", "chosen one": "O escolhido", "hell": "Inferno",
    "heaven": "Céu", "exorcism": "Exorcismo", "possession": "Possessão",
    "haunted house": "Casa assombrada", "occult": "Ocultismo",
    "alchemy": "Alquimia", "pirate": "Pirata", "treasure": "Tesouro",
    "treasure hunt": "Caça ao tesouro", "island": "Ilha", "sea": "Mar",
    "ocean": "Oceano", "ship": "Navio",
    # crime, ação e suspense
    "detective": "Detetive", "police": "Polícia", "investigation":
    "Investigação", "murder": "Assassinato", "serial killer":
    "Serial killer", "assassin": "Assassino", "hitman": "Matador de aluguel",
    "revenge": "Vingança", "heist": "Assalto", "bank robbery":
    "Assalto a banco", "kidnapping": "Sequestro", "mafia": "Máfia",
    "gangster": "Gângster", "gang": "Gangue", "drug dealer":
    "Traficante", "drugs": "Drogas", "prison": "Prisão", "prison escape":
    "Fuga da prisão", "escape": "Fuga", "spy": "Espião", "espionage":
    "Espionagem", "secret agent": "Agente secreto", "conspiracy":
    "Conspiração", "corruption": "Corrupção", "terrorism": "Terrorismo",
    "hostage": "Refém", "survival": "Sobrevivência", "chase":
    "Perseguição", "fight": "Luta", "tournament": "Torneio",
    "competition": "Competição", "mystery": "Mistério", "psychological thriller":
    "Suspense psicológico", "psychological": "Psicológico", "suspense":
    "Suspense", "lawyer": "Advogado", "trial": "Julgamento", "court":
    "Tribunal", "justice": "Justiça", "vigilante": "Justiceiro",
    "notebook": "Caderno", "genius": "Gênio", "cat and mouse": "Gato e rato",
    "mind game": "Jogo mental", "death game": "Jogo mortal",
    # guerra e história
    "war": "Guerra", "world war ii": "Segunda Guerra Mundial",
    "world war i": "Primeira Guerra Mundial", "civil war": "Guerra civil",
    "soldier": "Soldado", "army": "Exército", "military": "Militar",
    "battle": "Batalha", "rebellion": "Rebelião", "revolution":
    "Revolução", "historical": "Histórico", "period drama": "Drama de época",
    "ancient rome": "Roma Antiga", "ancient greece": "Grécia Antiga",
    "ancient egypt": "Egito Antigo", "feudal japan": "Japão feudal",
    "edo period": "Período Edo", "19th century": "Século XIX",
    "20th century": "Século XX", "1980s": "Anos 1980", "1990s": "Anos 1990",
    "1970s": "Anos 1970", "1960s": "Anos 1960", "politics": "Política",
    "president": "Presidente", "titan": "Titã", "titans": "Titãs",
    "giant": "Gigante", "walls": "Muralhas", "humanity": "Humanidade",
    # relações e sentimentos
    "friendship": "Amizade", "love": "Amor", "romance": "Romance",
    "first love": "Primeiro amor", "love triangle": "Triângulo amoroso",
    "unrequited love": "Amor não correspondido", "forbidden love":
    "Amor proibido", "marriage": "Casamento", "wedding": "Casamento",
    "divorce": "Divórcio", "family": "Família", "family relationships":
    "Relações familiares", "father son relationship": "Pai e filho",
    "father daughter relationship": "Pai e filha",
    "mother son relationship": "Mãe e filho",
    "mother daughter relationship": "Mãe e filha", "brother":
    "Irmão", "sister": "Irmã", "siblings": "Irmãos", "brothers": "Irmãos",
    "sibling relationship": "Irmãos", "twins": "Gêmeos", "orphan":
    "Órfão", "childhood": "Infância", "teenager": "Adolescente",
    "adolescence": "Adolescência", "loneliness": "Solidão", "grief":
    "Luto", "loss": "Perda", "betrayal": "Traição", "sacrifice":
    "Sacrifício", "redemption": "Redenção", "forgiveness": "Perdão",
    "trauma": "Trauma", "depression": "Depressão", "mental illness":
    "Doença mental", "suicide": "Suicídio", "bullying": "Bullying",
    "rivalry": "Rivalidade", "mentor": "Mentor", "teacher": "Professor",
    "student": "Estudante", "coming out": "Saindo do armário", "lgbt":
    "LGBT", "gay": "Gay", "lesbian": "Lésbica", "identity": "Identidade",
    "self-discovery": "Autodescoberta", "hope": "Esperança",
    "dream": "Sonho", "dreams": "Sonhos", "memory": "Memória",
    "amnesia": "Amnésia", "disability": "Deficiência", "deaf":
    "Surdez", "deaf-mute": "Surdo-mudo", "blindness": "Cegueira",
    "sign language": "Língua de sinais", "illness": "Doença",
    "cancer": "Câncer", "old age": "Velhice", "aging": "Envelhecimento",
    "acceptance": "Aceitação", "ambition": "Ambição", "greed": "Ganância",
    "power": "Poder", "freedom": "Liberdade", "slavery": "Escravidão",
    "racism": "Racismo", "poverty": "Pobreza", "class differences":
    "Diferenças sociais", "social issues": "Questões sociais",
    "religion": "Religião", "faith": "Fé",
    # lugares e cotidiano
    "japan": "Japão", "tokyo": "Tóquio", "china": "China", "korea":
    "Coreia", "new york city": "Nova York", "london, england": "Londres",
    "paris, france": "Paris", "brazil": "Brasil", "rio de janeiro":
    "Rio de Janeiro", "small town": "Cidade pequena", "village":
    "Vilarejo", "city": "Cidade", "forest": "Floresta", "desert":
    "Deserto", "jungle": "Selva", "mountain": "Montanha", "snow": "Neve",
    "winter": "Inverno", "summer": "Verão", "christmas": "Natal",
    "halloween": "Halloween", "road trip": "Viagem de carro", "travel":
    "Viagem", "hospital": "Hospital", "doctor": "Médico", "nurse":
    "Enfermeira", "music": "Música", "musical": "Musical", "band":
    "Banda", "singer": "Cantor", "idol": "Ídolo", "dance": "Dança",
    "art": "Arte", "artist": "Artista", "painter": "Pintor", "writer":
    "Escritor", "photography": "Fotografia", "cooking": "Culinária",
    "food": "Comida", "restaurant": "Restaurante", "chef": "Chef",
    "business": "Negócios", "office": "Escritório", "workplace":
    "Trabalho", "money": "Dinheiro", "gambling": "Jogos de azar",
    "video game": "Videogame", "internet": "Internet", "social media":
    "Redes sociais", "technology": "Tecnologia", "science": "Ciência",
    "scientist": "Cientista", "experiment": "Experimento",
    "genetic engineering": "Engenharia genética", "virus": "Vírus",
    "pandemic": "Pandemia", "epidemic": "Epidemia", "nature": "Natureza",
    "animals": "Animais", "animal": "Animal", "dog": "Cachorro", "cat":
    "Gato", "horse": "Cavalo", "wolf": "Lobo", "dinosaur": "Dinossauro",
    "shark": "Tubarão", "talking animal": "Animal falante",
    "anthropomorphism": "Antropomorfismo", "zoo": "Zoológico",
    "car": "Carro", "racing": "Corrida", "car race": "Corrida de carros",
    "train": "Trem", "airplane": "Avião", "baseball": "Beisebol",
    "basketball": "Basquete", "soccer": "Futebol", "football": "Futebol",
    "volleyball": "Vôlei", "boxing": "Boxe", "tennis": "Tênis",
    "swimming": "Natação", "wrestling": "Luta livre", "chess": "Xadrez",
    "comedy": "Comédia", "parody": "Paródia", "satire": "Sátira",
    "dark comedy": "Comédia sombria", "black comedy": "Comédia sombria",
    "romantic comedy": "Comédia romântica", "absurd": "Absurdo",
    "surreal": "Surreal", "nonlinear timeline": "Narrativa não linear",
    "flashback": "Flashback", "anthology": "Antologia", "mockumentary":
    "Falso documentário", "found footage": "Found footage",
    "woman director": "Dirigido por mulher", "female protagonist":
    "Protagonista feminina", "strong woman": "Mulher forte",
    "gore": "Gore", "violence": "Violência", "blood": "Sangue",
    "slasher": "Slasher", "body horror": "Horror corporal",
    "cult film": "Filme cult", "independent film": "Filme independente",
    "short film": "Curta-metragem", "silent film": "Filme mudo",
    "black and white": "Preto e branco", "stop motion": "Stop motion",
    "cgi": "Animação por computador", "computer animation":
    "Animação por computador", "hand-drawn animation":
    "Animação tradicional", "live action and animation":
    "Live action e animação", "live action remake": "Remake live action",
    "teen drama": "Drama adolescente", "medical drama": "Drama médico",
    "legal drama": "Drama jurídico", "crime boss": "Chefão do crime",
    "underworld": "Submundo", "hacker": "Hacker", "computer": "Computador",
}


def traduzir_genero_tmdb(nome):
    return GENEROS_TMDB_PT.get(normalizar_texto(nome), nome)


def traduzir_palavras_tmdb(palavras):
    """Palavras-chave do TMDB em português; as sem tradução saem."""
    return [PALAVRAS_TMDB_PT[normalizar_texto(p)] for p in palavras
            if normalizar_texto(p) in PALAVRAS_TMDB_PT]


def palavras_chave_wikidata(qid):
    """Temas da obra no Wikidata, só com rótulo em português."""
    url = API_WIKIDATA + "?" + urllib.parse.urlencode({
        "action": "wbgetentities", "format": "json", "ids": qid,
        "props": "claims",
    })
    claims = baixar_json(url).get("entities", {}).get(qid, {}).get(
        "claims", {})
    ids = []

    # Junta todas as propriedades de tema (assunto, cenário, época).
    for prop in PERFIS_PROPRIEDADES["audiovisual"]["palavras"]:
        ids += ids_de_propriedades(claims, (prop,), MAX_PALAVRAS_CHAVE_AUTO)

    ids = list(dict.fromkeys(ids))
    rotulos = rotulos_wikidata(ids, ("pt-br", "pt")) if ids else {}
    return [rotulos[i] for i in ids if rotulos.get(i)]


def _detalhar_tmdb(cand, tipo, chaves):
    caminho = f"/{cand['media_type']}/{cand['id']}"
    eh_serie = cand["media_type"] == "tv"
    d = baixar_json(_tmdb_url(
        caminho, chaves,
        append_to_response=("aggregate_credits,keywords,external_ids"
                            if eh_serie else "credits,keywords,external_ids")
    ))
    dados = _dados_vazios(cand["titulo"])
    dados["sinopse"] = (d.get("overview") or "").strip()

    if not dados["sinopse"]:
        # Muito anime não tem sinopse em português no TMDB: usa a inglesa.
        try:
            dados["sinopse"] = (baixar_json(_tmdb_url(
                caminho, chaves, language="en-US")).get("overview") or ""
            ).strip()
        except Exception as erro:
            dados["erros"].append(f"sinopse: {erro}")

    # Alguns gêneros de série o TMDB não traduz («Sci-Fi & Fantasy»).
    dados["generos"] = list(dict.fromkeys(
        traduzir_genero_tmdb(g["name"]) for g in d.get("genres", [])
        if g.get("name")))
    creditos = d.get("aggregate_credits") or d.get("credits") or {}
    elenco = sorted(creditos.get("cast", []),
                    key=lambda p: p.get("order", 999))
    dados["participantes"] = [
        _limpar_rotulo(_nome_latino_tmdb(p, chaves))
        for p in elenco[:MAX_PARTICIPANTES_AUTO] if p.get("name")
    ]
    diretores = [
        _limpar_rotulo(_nome_latino_tmdb(p, chaves))
        for p in _diretores_tmdb(creditos)
    ] or [
        _limpar_rotulo(p["name"]) for p in d.get("created_by", [])
        if p.get("name")
    ]
    dados["diretor"] = list(dict.fromkeys(diretores))
    dados["estudio"] = [
        _limpar_rotulo(p["name"]) for p in d.get("production_companies", [])
        if p.get("name")
    ]
    # Palavras-chave do TMDB só existem em inglês: primeiro os temas do
    # Wikidata (em português), depois as do TMDB que a tabela traduz.
    palavras = d.get("keywords") or {}
    do_wikidata = []
    qid = (d.get("external_ids") or {}).get("wikidata_id")

    if qid:
        try:
            do_wikidata = palavras_chave_wikidata(qid)
        except Exception as erro:
            dados["erros"].append(f"wikidata: {erro}")

    dados["palavras_chave"] = limpar_palavras_chave(
        do_wikidata + traduzir_palavras_tmdb(
            [k.get("name", "") for k in
             (palavras.get("keywords") or palavras.get("results") or [])]),
        dados["generos"])
    _baixar_capa(cand.get("capa_url"), dados)
    return dados


def _buscar_openlibrary(nome, tipo, chaves):
    base, ano = separar_ano(nome)
    url = API_OPENLIBRARY + "/search.json?" + urllib.parse.urlencode({
        "q": base or nome, "limit": 6,
        "fields": "key,title,author_name,first_publish_year,cover_i,"
                  "subject,publisher,place,time,person",
    })
    resultado = []

    for doc in baixar_json(url).get("docs", []):
        resultado.append({
            "fonte": FONTE_OPENLIBRARY, "id": doc.get("key", ""),
            "titulo": doc.get("title", ""), "ano": doc.get("first_publish_year"),
            "descricao": ", ".join(doc.get("author_name", [])[:3]),
            "capa_url": (IMG_OPENLIBRARY + f"{doc['cover_i']}-L.jpg")
            if doc.get("cover_i") else None,
            "autores": doc.get("author_name", []),
            "assuntos": doc.get("subject", []),
            "editoras": doc.get("publisher", []),
            "lugares": doc.get("place", []),
            "epocas": doc.get("time", []),
            "pontos": 1.0,
        })

    return resultado


def _detalhar_openlibrary(cand, tipo, chaves):
    dados = _dados_vazios(cand["titulo"])

    try:
        obra = baixar_json(f"{API_OPENLIBRARY}{cand['id']}.json")
        descricao = obra.get("description")

        if isinstance(descricao, dict):
            descricao = descricao.get("value")

        dados["sinopse"] = (descricao or "").strip()
    except Exception as erro:
        dados["erros"].append(f"sinopse: {erro}")

    dados["generos"] = [_limpar_rotulo(s) for s in cand.get("assuntos", [])[:8]]
    dados["diretor"] = [_limpar_rotulo(a) for a in cand.get("autores", [])]
    dados["estudio"] = [_limpar_rotulo(e) for e in cand.get("editoras", [])[:3]]
    dados["palavras_chave"] = limpar_palavras_chave(
        cand.get("lugares", [])[:3] + cand.get("epocas", [])[:2]
        + cand.get("assuntos", [])[8:20],
        dados["generos"])
    _baixar_capa(cand.get("capa_url"), dados)
    return dados


_FONTES_IMPL = {
    FONTE_WIKIPEDIA: (_buscar_wikipedia, _detalhar_wikipedia),
    FONTE_TMDB: (_buscar_tmdb, _detalhar_tmdb),
    FONTE_OPENLIBRARY: (_buscar_openlibrary, _detalhar_openlibrary),
}


def chave_tmdb_embutida():
    """Chave colocada no .exe pelo build; vazio quando roda pelo .py."""
    try:
        import _chave_tmdb_embutida as m
        dados = base64.b64decode(m.DADOS)
        mascara = m.MASCARA.encode("ascii")
        return bytes(
            b ^ mascara[i % len(mascara)] for i, b in enumerate(dados)
        ).decode("utf-8").strip()
    except Exception:
        return ""


def chaves_de_api(db=None):
    """Chaves disponíveis: ambiente, preferência do usuário ou embutida."""
    chave = os.environ.get("TMDB_API_KEY", "").strip()

    if not chave and db is not None:
        chave = (db.obter_preferencia(PREF_TMDB_CHAVE, "") or "").strip()

    if not chave:
        chave = chave_tmdb_embutida()

    return {FONTE_TMDB: chave} if chave else {}


def origem_chave_tmdb(db=None):
    """De onde vem a chave em uso: 'ambiente', 'salva', 'embutida' ou ''."""
    if os.environ.get("TMDB_API_KEY", "").strip():
        return "ambiente"

    if db is not None and (db.obter_preferencia(PREF_TMDB_CHAVE, "") or "").strip():
        return "salva"

    return "embutida" if chave_tmdb_embutida() else ""


def testar_chave_tmdb(chave):
    """(ok, mensagem). Faz uma consulta leve ao TMDB com a chave."""
    try:
        baixar_json(_tmdb_url("/configuration", {FONTE_TMDB: chave}))
        return True, "chave funcionando"
    except urllib.error.HTTPError as erro:
        if erro.code in (401, 403):
            return False, "o TMDB recusou esta chave (confira se é a v3)"

        return False, mensagem_de_erro(erro)
    except Exception as erro:
        return False, mensagem_de_erro(erro)


def buscar_em_fontes(nome, tipo, fontes, chaves=None, cancelamento=None):
    """
    Consulta as fontes em paralelo. Uma fonte que falha NÃO derruba as
    outras. Devolve (candidatos, erros) com erros = {fonte: mensagem}.
    """
    resultados, erros = {}, {}
    travas = threading.Lock()

    def consultar(fonte):
        try:
            candidatos = _FONTES_IMPL[fonte][0](nome, tipo, chaves or {})
        except ErroFonte as erro:
            with travas:
                erros[fonte] = str(erro)
            return
        except Exception as erro:
            with travas:
                erros[fonte] = mensagem_de_erro(erro)
            return

        with travas:
            resultados[fonte] = candidatos

    threads = [
        threading.Thread(target=consultar, args=(f,), daemon=True)
        for f in fontes if f in _FONTES_IMPL
    ]

    for t in threads:
        t.start()

    limite = time.time() + 30

    for t in threads:
        while t.is_alive() and time.time() < limite:
            if cancelamento is not None and cancelamento.is_set():
                break

            t.join(0.1)

    with travas:
        for fonte in fontes:
            if fonte in _FONTES_IMPL and fonte not in resultados \
                    and fonte not in erros:
                erros[fonte] = "tempo esgotado ou cancelado"

        ordenados = []

        for fonte in fontes:
            ordenados.extend(resultados.get(fonte, []))

    return ordenados, dict(erros)


def detalhar_candidato(candidato, tipo="", chaves=None):
    return _FONTES_IMPL[candidato["fonte"]][1](candidato, tipo, chaves or {})


def comparar_metadados(atual, achado):
    """
    Linhas da revisão: [{campo, rotulo, atual, novo, padrao}]. `atual` tem
    os valores do formulário (texto); `achado` é o resultado da fonte.
    Só entram campos em que a fonte trouxe algo diferente do atual;
    `padrao` (marcado por padrão) só é True quando o campo atual está vazio
    — nada é sobrescrito sem o usuário marcar.
    """
    linhas = []

    for campo, rotulo, limite in CAMPOS_METADADOS:
        if campo == "capa":
            if not achado.get("capa_bytes"):
                continue

            atual_capa = atual.get("capa") or ""
            linhas.append({
                "campo": campo, "rotulo": rotulo,
                "atual": os.path.basename(atual_capa) if atual_capa
                else "(sem capa)",
                "novo": f"nova imagem ({len(achado['capa_bytes']) // 1024} KB)",
                "padrao": not atual_capa,
            })
            continue

        valor = achado.get(campo)

        if isinstance(valor, list):
            valor = ", ".join(valor[:limite])

        valor = (valor or "").strip()
        existente = (atual.get(campo) or "").strip()

        if not valor or normalizar_texto(valor) == normalizar_texto(existente):
            continue

        linhas.append({
            "campo": campo, "rotulo": rotulo, "atual": existente,
            "novo": valor, "padrao": not existente,
        })

    return linhas


# ---------- Capas: processamento e arquivos ----------

TAM_CAPA_ARMAZENADA = (TAM_CAPA[0] * 2, TAM_CAPA[1] * 2)
MODO_CAPA_PREENCHER = "preencher"
MODO_CAPA_AJUSTAR = "ajustar"
MODO_CAPA_ORIGINAL = "original"
MODOS_CAPA = (
    (MODO_CAPA_PREENCHER, "Preencher (corta as bordas)"),
    (MODO_CAPA_AJUSTAR, "Ajustar (mostra a imagem inteira, com faixas)"),
    (MODO_CAPA_ORIGINAL, "Original (sem alterar)"),
)


LIMITE_RECORTE_AUTO = 0.25   # até 25% de diferença do formato do card: recorta


def enquadrar_capa_auto(imagem, tamanho):
    """
    Enquadramento automático da capa no card (largura, altura), sem esticar.
    Se a imagem já tem quase o formato de pôster, recorta o centro e
    preenche o card. Se é bem diferente (álbum quadrado, imagem horizontal),
    mostra a imagem inteira sobre uma versão desfocada e escurecida dela.
    """
    from PIL import ImageFilter

    largura, altura = tamanho
    imagem = imagem.convert("RGB")
    proporcao = (imagem.width / imagem.height) / (largura / altura)

    def recortar(im):
        escala = max(largura / im.width, altura / im.height)
        novo = (max(1, round(im.width * escala)),
                max(1, round(im.height * escala)))
        redim = im.resize(novo, FILTRO_REDIM)
        esq = (novo[0] - largura) // 2
        topo = (novo[1] - altura) // 2
        return redim.crop((esq, topo, esq + largura, topo + altura))

    if abs(proporcao - 1) <= LIMITE_RECORTE_AUTO:
        return recortar(imagem)

    fundo = recortar(imagem).filter(
        ImageFilter.GaussianBlur(max(4, largura // 15)))
    fundo = Image.blend(fundo, Image.new("RGB", fundo.size, "#000000"), 0.45)
    frente = imagem.copy()
    frente.thumbnail((largura, altura), FILTRO_REDIM)
    fundo.paste(frente, ((largura - frente.width) // 2,
                         (altura - frente.height) // 2))
    return fundo


def diagnosticar_capa(caminho):
    """'sem_capa' | 'ausente' | 'invalida' | 'ok' (sem alterar nada)."""
    if not caminho:
        return "sem_capa"

    if not os.path.isfile(caminho):
        return "ausente"

    if not PIL_DISPONIVEL:
        return "ok" if os.path.getsize(caminho) > 0 else "invalida"

    try:
        with Image.open(caminho) as imagem:
            imagem.verify()
        return "ok"
    except Exception:
        return "invalida"


def processar_capa(conteudo, modo=MODO_CAPA_PREENCHER):
    """
    Bytes de imagem -> (bytes_processados, extensão). Preencher recorta ao
    formato do card; Ajustar mostra a imagem inteira com faixas escuras;
    Original devolve o conteúdo intacto. Sem Pillow devolve o original.
    Levanta ValueError se a imagem for inválida.
    """
    if not conteudo:
        raise ValueError("Imagem vazia.")

    if not PIL_DISPONIVEL:
        return conteudo, ".jpg"

    try:
        with Image.open(io.BytesIO(conteudo)) as origem:
            origem.load()
            formato = (origem.format or "").lower()
            imagem = origem.convert("RGB")
    except Exception as erro:
        raise ValueError(f"Imagem inválida: {erro}") from erro

    if modo == MODO_CAPA_ORIGINAL:
        ext = {"png": ".png", "gif": ".gif", "webp": ".webp"}.get(
            formato, ".jpg")
        return conteudo, ext

    largura, altura = TAM_CAPA_ARMAZENADA

    if modo == MODO_CAPA_AJUSTAR:
        copia = imagem.copy()
        copia.thumbnail((largura, altura), FILTRO_REDIM)
        fundo = Image.new("RGB", (largura, altura), FUNDO_CARD)
        fundo.paste(copia, ((largura - copia.width) // 2,
                            (altura - copia.height) // 2))
        resultado = fundo
    else:
        escala = max(largura / imagem.width, altura / imagem.height)
        novo = (max(1, round(imagem.width * escala)),
                max(1, round(imagem.height * escala)))
        redim = imagem.resize(novo, FILTRO_REDIM)
        esq = (novo[0] - largura) // 2
        topo = (novo[1] - altura) // 2
        resultado = redim.crop((esq, topo, esq + largura, topo + altura))

    saida = io.BytesIO()
    resultado.save(saida, "JPEG", quality=92)
    return saida.getvalue(), ".jpg"


def gravar_capa_nova(conteudo, nome_base, ext=".jpg", pasta=None):
    """
    Grava a capa com nome ÚNICO (nunca sobrescreve outra) de forma atômica:
    escreve em .part e renomeia. Devolve o caminho.
    """
    pasta = pasta or PASTA_CAPAS
    os.makedirs(pasta, exist_ok=True)
    ext = ext if ext.startswith(".") else "." + ext
    destino = _nome_unico(os.path.join(
        pasta, f"capa_{nome_arquivo_seguro(nome_base) or 'item'}{ext}"))

    try:
        with open(destino + ".part", "wb") as arquivo:
            arquivo.write(conteudo)

        os.replace(destino + ".part", destino)
    except OSError as erro:
        try:
            os.remove(destino + ".part")
        except OSError:
            pass

        raise ErroBackup("Não foi possível gravar a capa: "
                         + _mensagem_os(erro)) from erro

    return destino


def importar_capa_arquivo(caminho, nome_base, modo=MODO_CAPA_PREENCHER):
    """Lê uma imagem do usuário (sem alterá-la), processa e grava a cópia."""
    try:
        with open(caminho, "rb") as arquivo:
            conteudo = arquivo.read(MAX_BYTES_CAPA * 3 + 1)
    except OSError as erro:
        raise ValueError(f"Não foi possível ler a imagem: {erro}") from erro

    if len(conteudo) > MAX_BYTES_CAPA * 3:
        raise ValueError("Imagem grande demais (máx. 24 MB).")

    dados, ext = processar_capa(conteudo, modo)
    return gravar_capa_nova(dados, nome_base, ext)


def centralizar_janela(janela, pai):
    """Posiciona a janela no centro do pai, sempre dentro da tela."""
    try:
        janela.update_idletasks()
        w, h = janela.winfo_reqwidth(), janela.winfo_reqheight()
        x = pai.winfo_rootx() + (pai.winfo_width() - w) // 2
        y = pai.winfo_rooty() + (pai.winfo_height() - h) // 2
        x = max(0, min(x, janela.winfo_screenwidth() - w))
        y = max(0, min(y, janela.winfo_screenheight() - h))
        janela.geometry(f"+{x}+{y}")
    except tk.TclError:
        pass


def descartar_capa_orfa(db, caminho, ignorar_ids=()):
    """
    Apaga a imagem da PASTA DE CAPAS do app só se nenhum item (fora
    ignorar_ids) a usa. Nunca toca em arquivos fora dessa pasta.
    Devolve True se apagou.
    """
    if not caminho:
        return False

    try:
        pasta = os.path.normcase(os.path.abspath(PASTA_CAPAS))
        alvo = os.path.normcase(os.path.abspath(caminho))

        if os.path.dirname(alvo) != pasta or not os.path.isfile(caminho):
            return False

        if db.capa_em_uso(caminho, ignorar_ids):
            return False

        os.remove(caminho)
        return True
    except OSError:
        return False


def criar_previa_capa(pai, tamanho=TAM_CAPA):
    """
    Caixa de prévia com tamanho FIXO em pixels (um Label sem imagem
    interpretaria width/height como caracteres/linhas e ficaria enorme).
    Devolve o Label interno; use mostrar_previa(label, origem, tamanho).
    """
    caixa = tk.Frame(pai, bg="#101010", width=tamanho[0], height=tamanho[1])
    caixa.pack_propagate(False)
    rotulo = tk.Label(
        caixa, bg="#101010", text="", fg=COR_APAGADA, compound="center",
        wraplength=tamanho[0] - 12, justify="center", font=("Segoe UI", 8))
    rotulo.pack(fill="both", expand=True)
    rotulo.caixa = caixa
    return rotulo


def foto_previa(origem, tamanho=TAM_CAPA):
    """
    PhotoImage reduzida (proporcional) para `tamanho`, de bytes ou caminho;
    None se não for possível. Sem Pillow usa o leitor do Tk (PNG/GIF).
    A decodificação já sai reduzida, então fotos enormes não pesam.
    """
    if PIL_DISPONIVEL:
        try:
            im = Image.open(
                io.BytesIO(origem) if isinstance(origem, bytes) else origem)

            with im:
                im.draft("RGB", (tamanho[0] * 2, tamanho[1] * 2))
                im = im.convert("RGB")
                im.thumbnail(tamanho, FILTRO_REDIM)
                return ImageTk.PhotoImage(im)
        except Exception:
            return None

    try:
        kwargs = {"data": origem} if isinstance(origem, bytes) else {"file": origem}
        foto = tk.PhotoImage(**kwargs)
        fator = max(1, math.ceil(foto.width() / tamanho[0]),
                    math.ceil(foto.height() / tamanho[1]))
        return foto.subsample(fator) if fator > 1 else foto
    except tk.TclError:
        return None


def mostrar_previa(rotulo, origem, tamanho=TAM_CAPA, vazio="(sem imagem)"):
    """Mostra a prévia (ou o motivo de não haver) no Label de criar_previa_capa."""
    rotulo.configure(image="", text=vazio)
    rotulo._foto = None

    if not origem:
        return

    if isinstance(origem, str) and diagnosticar_capa(origem) != "ok":
        rotulo.configure(text="⚠ imagem ausente ou inválida")
        return

    foto = foto_previa(origem, tamanho)

    if foto is None:
        rotulo.configure(
            text="⚠ imagem inválida" if PIL_DISPONIVEL
            else "(prévia indisponível neste formato sem o Pillow)")
        return

    rotulo.configure(image=foto, text="")
    rotulo._foto = foto


def foto_ampliada(caminho, limite):
    """
    PhotoImage da capa ajustada (proporcional) a `limite` (largura, altura).
    Reduz se for maior; amplia se for menor (até 4x) para facilitar a
    visualização. None se não for possível carregar.
    """
    if PIL_DISPONIVEL:
        try:
            with Image.open(caminho) as im:
                im = im.convert("RGB")
                escala = min(limite[0] / im.width, limite[1] / im.height, 4.0)
                novo = (max(1, int(im.width * escala)),
                        max(1, int(im.height * escala)))
                return ImageTk.PhotoImage(im.resize(novo, FILTRO_REDIM))
        except Exception:
            return None

    try:
        foto = tk.PhotoImage(file=caminho)
        fator = max(1, math.ceil(foto.width() / limite[0]),
                    math.ceil(foto.height() / limite[1]))

        if fator > 1:
            return foto.subsample(fator)

        zoom = max(1, min(int(limite[0] // foto.width()),
                          int(limite[1] // foto.height()), 3))
        return foto.zoom(zoom) if zoom > 1 else foto
    except tk.TclError:
        return None


class JanelaCapaAmpliada(tk.Toplevel):
    """
    Capa em tamanho grande. Clique na imagem, Esc ou o botão fecham.
    Só leitura: não altera a capa nem o item.
    """

    def __init__(self, master, nome, caminho):
        super().__init__(master)
        configurar_tema_escuro(self)
        self.configure(bg="#000000")
        self.title(nome or "Capa")
        self.transient(master)
        self.resizable(False, False)
        limite = (int(self.winfo_screenwidth() * 0.8),
                  int(self.winfo_screenheight() * 0.8))
        self.foto = foto_ampliada(caminho, limite)
        self.lbl = tk.Label(
            self, bg="#000000", fg=COR_APAGADA, cursor="hand2",
            image=self.foto if self.foto else "",
            text="" if self.foto else "⚠ Não foi possível carregar a capa.")
        self.lbl.pack(padx=10, pady=(10, 4))
        tk.Label(
            self, text=nome or "", bg="#000000", fg="white",
            font=("Segoe UI", 10, "bold")
        ).pack(pady=(0, 2))
        tk.Label(
            self, text="Clique na imagem ou pressione Esc para fechar",
            bg="#000000", fg="#777777", font=("Segoe UI", 8)
        ).pack(pady=(0, 8))
        self.lbl.bind("<Button-1>", lambda e: self.destroy())
        self.bind("<Escape>", lambda e: self.destroy())
        self.protocol("WM_DELETE_WINDOW", self.destroy)
        centralizar_janela(self, master)
        self.focus_set()


class JanelaSeletorCapa(tk.Toplevel):
    """
    Escolher, ajustar, substituir ou remover a capa de um item.

    Mostra a capa atual e a prévia da nova (Preencher/Ajustar/Original).
    Nada é gravado até «Aplicar»; «Cancelar» mantém a capa antiga. A
    antiga também só é descartada pelo chamador DEPOIS de salvar.
    ao_aplicar(caminho_novo | None). None = remover a capa.
    """

    def __init__(self, master, capa_atual, nome_base, ao_aplicar):
        super().__init__(master)
        configurar_tema_escuro(self)
        self.configure(bg=FUNDO_CARD)
        self.capa_atual, self.nome_base = capa_atual, nome_base
        self.ao_aplicar = ao_aplicar
        self._origem = None
        self._bytes_novos = None
        self._ext_nova = ".jpg"
        self._remover = False
        self._fotos = {}
        self.title("Capa")
        self.transient(master)
        self.resizable(False, False)
        self.protocol("WM_DELETE_WINDOW", self.destroy)

        corpo = ttk.Frame(self, padding=14, style="Escuro.TFrame")
        corpo.pack(fill="both", expand=True)
        quadro = ttk.Frame(corpo, style="Escuro.TFrame")
        quadro.pack()

        for coluna, titulo, chave in (
            (0, "Capa atual", "atual"), (1, "Nova capa (prévia)", "nova")
        ):
            sub = ttk.Frame(quadro, style="Escuro.TFrame")
            sub.grid(row=0, column=coluna, padx=12)
            ttk.Label(sub, text=titulo, style="Escuro.TLabel").pack()
            rotulo = criar_previa_capa(sub)
            rotulo.caixa.pack(pady=4)
            setattr(self, f"lbl_{chave}", rotulo)

        self.var_estado = tk.StringVar(value="")
        ttk.Label(
            corpo, textvariable=self.var_estado, style="EscuroCinza.TLabel",
            wraplength=px(360)
        ).pack(pady=(6, 2))

        self.var_modo = tk.StringVar(value=MODOS_CAPA[0][1])
        linha = ttk.Frame(corpo, style="Escuro.TFrame")
        linha.pack(fill="x", pady=6)
        ttk.Label(linha, text="Enquadramento:", style="Escuro.TLabel").pack(
            side="left")
        self.combo_modo = ttk.Combobox(
            linha, state="readonly", style="Escuro.TCombobox", width=34,
            textvariable=self.var_modo, values=[r for _, r in MODOS_CAPA]
        )
        self.combo_modo.pack(side="left", padx=8)
        self.combo_modo.bind("<<ComboboxSelected>>", lambda e: self._prever())

        if not PIL_DISPONIVEL:
            ttk.Label(
                corpo, style="EscuroCinza.TLabel", wraplength=px(360),
                text="Pillow não está instalado: a imagem será copiada sem "
                     "enquadramento e sem prévia."
            ).pack()

        botoes = ttk.Frame(corpo, style="Escuro.TFrame")
        botoes.pack(fill="x", pady=(8, 0))
        ttk.Button(botoes, text="Escolher imagem...", style="Escuro.TButton",
                   command=self._escolher).pack(side="left")
        ttk.Button(botoes, text="Remover capa", style="Escuro.TButton",
                   command=self._marcar_remocao).pack(side="left", padx=6)
        self.btn_aplicar = ttk.Button(
            botoes, text="Aplicar", style="Destaque.TButton",
            command=self._aplicar, state="disabled"
        )
        self.btn_aplicar.pack(side="right")
        ttk.Button(botoes, text="Cancelar", style="Escuro.TButton",
                   command=self.destroy).pack(side="right", padx=6)

        self._mostrar(self.lbl_atual, self.capa_atual)
        self.update_idletasks()
        centralizar_janela(self, master)
        diag = diagnosticar_capa(capa_atual)
        self.var_estado.set({
            "ausente": "⚠ O arquivo da capa atual não foi encontrado.",
            "invalida": "⚠ A capa atual não é uma imagem válida.",
            "sem_capa": "Este item ainda não tem capa.", "ok": "",
        }[diag])

    def _modo(self):
        for chave, rotulo in MODOS_CAPA:
            if rotulo == self.var_modo.get():
                return chave

        return MODO_CAPA_PREENCHER

    def _mostrar(self, rotulo, origem):
        mostrar_previa(rotulo, origem)

    def _escolher(self):
        caminho = filedialog.askopenfilename(
            parent=self, title="Selecione a imagem de capa",
            filetypes=[("Imagens", "*.jpg *.jpeg *.png *.gif *.bmp *.webp")]
        )

        if caminho:
            self.carregar_arquivo(caminho)

    def carregar_arquivo(self, caminho):
        try:
            with open(caminho, "rb") as arquivo:
                conteudo = arquivo.read(MAX_BYTES_CAPA * 3 + 1)

            if len(conteudo) > MAX_BYTES_CAPA * 3:
                raise ValueError("Imagem grande demais (máx. 24 MB).")

            processar_capa(conteudo, MODO_CAPA_ORIGINAL)  # valida
        except (OSError, ValueError) as erro:
            self.var_estado.set(f"⚠ {erro}")
            messagebox.showerror(
                "Imagem inválida",
                f"Esta imagem não pôde ser usada:\n{erro}\n\n"
                "A capa anterior foi mantida.", parent=self
            )
            return False

        self._origem, self._remover = conteudo, False
        self._prever()
        return True

    def _prever(self):
        if self._origem is None:
            return

        try:
            self._bytes_novos, self._ext_nova = processar_capa(
                self._origem, self._modo())
        except ValueError as erro:
            self.var_estado.set(f"⚠ {erro}")
            return

        self._mostrar(self.lbl_nova, self._bytes_novos)
        self.var_estado.set("A capa atual só é trocada quando você aplicar "
                            "e salvar o item.")
        self.btn_aplicar.configure(state="normal")

    def _marcar_remocao(self):
        self._origem = self._bytes_novos = None
        self._remover = True
        self.lbl_nova.configure(image="", text="(capa será removida)")
        self.lbl_nova._foto = None
        self.var_estado.set("A capa será removida ao salvar o item.")
        self.btn_aplicar.configure(state="normal")

    def _capa_atual_identica(self):
        """Reaplicar a mesma imagem reaproveita o arquivo (sem cópia nova)."""
        try:
            if (
                self.capa_atual and os.path.isfile(self.capa_atual)
                and os.path.getsize(self.capa_atual) == len(self._bytes_novos)
            ):
                with open(self.capa_atual, "rb") as arquivo:
                    if arquivo.read() == self._bytes_novos:
                        return self.capa_atual
        except OSError:
            pass

        return None

    def _aplicar(self):
        callback = self.ao_aplicar

        if self._remover:
            self.destroy()
            callback(None)
            return

        try:
            caminho = self._capa_atual_identica() or gravar_capa_nova(
                self._bytes_novos, self.nome_base, self._ext_nova)
        except ErroBackup as erro:
            messagebox.showerror("Capa", str(erro), parent=self)
            return

        self.destroy()
        callback(caminho)


# ---------- Banco ----------

def chave_classificacao(texto):
    """
    Chave de comparação de classificações: sem acentos, sem caixa e com
    plural simples unificado ("Filmes" == "Filme").
    """
    valor = normalizar_texto(texto)

    if len(valor) > 3 and valor.endswith("s"):
        valor = valor[:-1]

    return valor


def chaves_tags(texto):
    """Conjunto de tags completas (normalizadas) de um campo 'a, b, c'."""
    return frozenset(normalizar_texto(t) for t in partes_tags(texto))


# Dados por item usados só para filtrar/ordenar (uma consulta para todos).
MetaItem = namedtuple("MetaItem", (
    "nome_chave generos participantes classificacao acessado "
    "ultimo_acesso criado_em favorito colecoes"
))


class BancoCatalogo:
    CAMPOS_CARD = "id, nome, arquivos, capa, palavras_chave, generos"

    def __init__(self, db_path=DB_PATH):
        self.db_path = db_path
        self.pasta_backups = os.path.join(
            os.path.dirname(os.path.abspath(db_path)), PASTA_BACKUPS_NOME
        )
        self.conn = sqlite3.connect(db_path)
        self.conn.execute("PRAGMA foreign_keys = ON")
        # Busca sem diferenciar caixa nem acentos (LOWER do SQLite só
        # trata ASCII).
        self.conn.create_function(
            "norm", 1, normalizar_texto, deterministic=True
        )
        self._cache_todos = None
        self._cache_meta = None

        self.conn.execute("""
            CREATE TABLE IF NOT EXISTS itens (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                nome TEXT NOT NULL,
                arquivos TEXT,
                capa TEXT,
                palavras_chave TEXT,
                generos TEXT
            )
        """)

        versao_inicial = self.conn.execute("PRAGMA user_version").fetchone()[0]

        if versao_inicial < SCHEMA_VERSAO:
            # Antes de qualquer alteração no banco legado.
            self._fazer_backup_pre_migracao(versao_inicial)

        colunas = {
            coluna[1]
            for coluna in self.conn.execute("PRAGMA table_info(itens)")
        }

        for nome in (
            "arquivos",
            "acessados",
            "ultimo_acesso",
            "participantes",
            "classificacao",
            "sinopse",
            "tipo",
            "diretor",
            "estudio"
        ):
            if nome not in colunas:
                self.conn.execute(f"ALTER TABLE itens ADD COLUMN {nome} TEXT")
                colunas.add(nome)

        if "caminho" in colunas:
            linhas = self.conn.execute(
                "SELECT id, caminho, arquivos FROM itens"
            ).fetchall()

            for item_id, caminho, arquivos in linhas:
                if caminho and not arquivos:
                    texto = codificar_grupos([[None, [("Arquivo", caminho)]]])
                    self.conn.execute(
                        "UPDATE itens SET arquivos=? WHERE id=?",
                        (texto, item_id)
                    )

        self.conn.commit()
        self._migrar_navegacao(colunas)

    # ----- migração (favoritos, coleções, preferências, data) -----

    def _fazer_backup_pre_migracao(self, versao=0):
        """
        Cópia do banco ANTES de qualquer alteração estrutural, feita com a
        API de backup do SQLite (consistente mesmo com o arquivo aberto).
        Nome único em backups/: nunca sobrescreve uma cópia anterior.
        """
        if self.db_path in (":memory:", "") or not os.path.isfile(self.db_path):
            return

        total = self.conn.execute("SELECT COUNT(*) FROM itens").fetchone()[0]

        if not total:
            return

        try:
            os.makedirs(self.pasta_backups, exist_ok=True)
            carimbo = datetime.now().strftime("%Y%m%d-%H%M%S")
            destino = os.path.join(
                self.pasta_backups,
                f"pre-migracao-v{versao}-para-v{SCHEMA_VERSAO}-{carimbo}.db"
            )
            contador = 1

            while os.path.exists(destino):
                destino = destino[:-3] + f"-{contador}.db"
                contador += 1

            copia = sqlite3.connect(destino + ".part")

            try:
                self.conn.backup(copia)
            finally:
                copia.close()

            os.replace(destino + ".part", destino)
        except (sqlite3.Error, OSError):
            # A proteção extra não impede o uso do app (ex.: disco cheio).
            try:
                os.remove(destino + ".part")
            except (OSError, UnboundLocalError):
                pass

    def _migrar_navegacao(self, colunas):
        """
        Migração aditiva e idempotente: só cria o que falta, nunca
        recria nem apaga dados existentes.

        - itens.criado_em: data de cadastro (NULL nos itens antigos, que
          não têm data confiável; o desempate usa o id).
        - favoritos, colecoes, colecao_itens: com chaves estrangeiras.
        - preferencias: chave/valor (ex.: modo de visualização).
        """
        versao = self.conn.execute("PRAGMA user_version").fetchone()[0]

        if "criado_em" not in colunas:
            self.conn.execute("ALTER TABLE itens ADD COLUMN criado_em TEXT")

        self.conn.execute("""
            CREATE TABLE IF NOT EXISTS favoritos (
                item_id INTEGER PRIMARY KEY
                    REFERENCES itens(id) ON DELETE CASCADE,
                criado_em TEXT
            )
        """)
        self.conn.execute("""
            CREATE TABLE IF NOT EXISTS colecoes (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                nome TEXT NOT NULL,
                criado_em TEXT
            )
        """)
        self.conn.execute(
            "CREATE UNIQUE INDEX IF NOT EXISTS idx_colecoes_nome "
            "ON colecoes(nome COLLATE NOCASE)"
        )
        self.conn.execute("""
            CREATE TABLE IF NOT EXISTS colecao_itens (
                colecao_id INTEGER NOT NULL
                    REFERENCES colecoes(id) ON DELETE CASCADE,
                item_id INTEGER NOT NULL
                    REFERENCES itens(id) ON DELETE CASCADE,
                adicionado_em TEXT,
                PRIMARY KEY (colecao_id, item_id)
            )
        """)
        self.conn.execute(
            "CREATE INDEX IF NOT EXISTS idx_colecao_itens_item "
            "ON colecao_itens(item_id)"
        )
        self.conn.execute("""
            CREATE TABLE IF NOT EXISTS preferencias (
                chave TEXT PRIMARY KEY,
                valor TEXT
            )
        """)
        # v2: cópia de segurança dos itens excluídos (desfazer exclusão).
        self.conn.execute("""
            CREATE TABLE IF NOT EXISTS lixeira (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                item_id INTEGER,
                nome TEXT,
                dados TEXT NOT NULL,
                excluido_em TEXT NOT NULL
            )
        """)

        # Associações órfãs (ex.: item apagado por versão antiga do app).
        self.conn.execute(
            "DELETE FROM favoritos WHERE item_id NOT IN (SELECT id FROM itens)"
        )
        self.conn.execute(
            "DELETE FROM colecao_itens "
            "WHERE item_id NOT IN (SELECT id FROM itens) "
            "OR colecao_id NOT IN (SELECT id FROM colecoes)"
        )

        if versao < 3:
            self._migrar_classificacao_para_tipo()

        if versao < 4:
            self._migrar_limpar_generos()

        self._criar_tabelas_acompanhamento()

        if versao < SCHEMA_VERSAO:
            self.conn.execute(f"PRAGMA user_version = {SCHEMA_VERSAO}")

        self.conn.commit()

    def _criar_tabelas_acompanhamento(self):
        """
        v5 (aditiva). Só CRIA tabelas; `acessados` e `ultimo_acesso` ficam
        intactos e continuam sendo a fonte do histórico antigo. Histórico
        anterior à v5 não tem data por arquivo nem «último arquivo»: esses
        campos ficam vazios (nada é inventado).
        """
        self.conn.execute("""
            CREATE TABLE IF NOT EXISTS acompanhamento (
                item_id INTEGER PRIMARY KEY
                    REFERENCES itens(id) ON DELETE CASCADE,
                status TEXT,
                dropado INTEGER NOT NULL DEFAULT 0,
                dropado_em TEXT,
                ultimo_caminho TEXT,
                ultimo_em TEXT,
                atualizado_em TEXT
            )
        """)
        self.conn.execute("""
            CREATE TABLE IF NOT EXISTS arquivos_progresso (
                item_id INTEGER NOT NULL
                    REFERENCES itens(id) ON DELETE CASCADE,
                caminho TEXT NOT NULL,
                primeiro_acesso TEXT,
                ultimo_acesso TEXT,
                vezes INTEGER NOT NULL DEFAULT 0,
                assistido_em TEXT,
                PRIMARY KEY (item_id, caminho)
            )
        """)

    def _migrar_limpar_generos(self):
        """
        v4. Gêneros gravados como «Filme de mistério» passam a «Mistério».
        Só reescreve linhas em que a limpeza muda algo (o backup
        pré-migração já foi feito).
        """
        for item_id, generos in self.conn.execute(
            "SELECT id, generos FROM itens WHERE generos IS NOT NULL"
        ).fetchall():
            limpo = limpar_generos(generos)

            if limpo != (generos or "").strip():
                self.conn.execute(
                    "UPDATE itens SET generos=? WHERE id=?", (limpo, item_id))

    def _migrar_classificacao_para_tipo(self):
        """
        v3. Só PREENCHE: onde «O que é?» (tipo) está vazio e existe uma
        classificação antiga, o valor antigo passa a ser o tipo. Nada é
        apagado nem sobrescrito. Se os dois já existem e divergem, o tipo
        prevalece na biblioteca e o valor antigo fica intacto na coluna
        `classificacao`; a quantidade de conflitos é guardada em
        preferencias['migracao_v3_conflitos'] para conferência.
        """
        self.conn.execute(
            "UPDATE itens SET tipo = TRIM(classificacao) "
            "WHERE (tipo IS NULL OR TRIM(tipo) = '') "
            "AND classificacao IS NOT NULL AND TRIM(classificacao) <> ''")
        conflitos = sum(
            1 for tipo, antiga in self.conn.execute(
                "SELECT tipo, classificacao FROM itens "
                "WHERE TRIM(COALESCE(tipo, '')) <> '' "
                "AND TRIM(COALESCE(classificacao, '')) <> ''")
            if chave_classificacao(tipo) != chave_classificacao(antiga))
        self.conn.execute(
            "INSERT OR REPLACE INTO preferencias (chave, valor) VALUES (?, ?)",
            ("migracao_v3_conflitos", str(conflitos)))

    @staticmethod
    def _unificar_tipo(tipo, classificacao):
        """
        O tipo («O que é?») manda. `classificacao` só vale como alternativa
        para chamadores antigos que não informam o tipo; as duas colunas
        sempre são gravadas com o mesmo valor.
        """
        valor = (tipo or "").strip() or (classificacao or "").strip()
        return valor, valor

    def inserir(
        self, nome, arquivos_texto, capa, palavras_chave, generos,
        participantes="", classificacao="", sinopse="",
        tipo="", diretor="", estudio=""
    ):
        tipo, classificacao = self._unificar_tipo(tipo, classificacao)
        generos = limpar_generos(generos)
        cur = self.conn.execute("""
            INSERT INTO itens (
                nome, arquivos, capa, palavras_chave, generos,
                acessados, participantes, classificacao, sinopse,
                tipo, diretor, estudio, criado_em
            )
            VALUES (?, ?, ?, ?, ?, '', ?, ?, ?, ?, ?, ?, ?)
        """, (
            nome, arquivos_texto, capa, palavras_chave, generos,
            participantes, classificacao, sinopse, tipo, diretor, estudio,
            datetime.now().isoformat()
        ))

        self.conn.commit()
        return cur.lastrowid

    def atualizar(
        self, item_id, nome, arquivos_texto, capa, palavras_chave, generos,
        participantes="", classificacao="", sinopse="",
        tipo="", diretor="", estudio=""
    ):
        tipo, classificacao = self._unificar_tipo(tipo, classificacao)
        generos = limpar_generos(generos)
        self.conn.execute("""
            UPDATE itens SET
                nome=?, arquivos=?, capa=?, palavras_chave=?, generos=?,
                participantes=?, classificacao=?, sinopse=?,
                tipo=?, diretor=?, estudio=?
            WHERE id=?
        """, (
            nome, arquivos_texto, capa, palavras_chave, generos,
            participantes, classificacao, sinopse,
            tipo, diretor, estudio, item_id
        ))

        self.conn.commit()

    def remover(self, item_id, guardar_na_lixeira=True):
        """
        Remove o item do CATÁLOGO (nunca os arquivos do disco). Antes, guarda
        uma cópia na lixeira para permitir desfazer; favorito e associações
        também são removidos, na mesma transação.
        """
        try:
            lixeira_id = (
                self._guardar_na_lixeira(item_id) if guardar_na_lixeira
                else None
            )

            self.conn.execute(
                "DELETE FROM favoritos WHERE item_id=?", (item_id,)
            )
            self.conn.execute(
                "DELETE FROM colecao_itens WHERE item_id=?", (item_id,)
            )
            self.conn.execute("DELETE FROM itens WHERE id=?", (item_id,))
            self.conn.commit()
            return lixeira_id
        except sqlite3.Error:
            self.conn.rollback()
            raise

    # ----- lixeira (desfazer exclusão) -----

    def _guardar_na_lixeira(self, item_id):
        cur = self.conn.execute("SELECT * FROM itens WHERE id=?", (item_id,))
        linha = cur.fetchone()

        if linha is None:
            return None

        colunas = [c[0] for c in cur.description]
        registro = dict(zip(colunas, linha))
        colecoes = [
            c for (c,) in self.conn.execute(
                "SELECT colecao_id FROM colecao_itens WHERE item_id=?",
                (item_id,)
            )
        ]
        acomp = self.conn.execute(
            "SELECT status, dropado, dropado_em, ultimo_caminho, ultimo_em "
            "FROM acompanhamento WHERE item_id=?", (item_id,)).fetchone()
        progresso = self.conn.execute(
            "SELECT caminho, primeiro_acesso, ultimo_acesso, vezes, "
            "assistido_em FROM arquivos_progresso WHERE item_id=?",
            (item_id,)).fetchall()
        pacote = {
            "registro": registro,
            "favorito": self.eh_favorito(item_id),
            "colecoes": colecoes,
            "acompanhamento": list(acomp) if acomp else None,
            "progresso": [list(p) for p in progresso],
        }
        cur = self.conn.execute(
            "INSERT INTO lixeira (item_id, nome, dados, excluido_em) "
            "VALUES (?, ?, ?, ?)",
            (
                item_id, registro.get("nome") or "",
                json.dumps(pacote, ensure_ascii=False),
                datetime.now().isoformat()
            )
        )
        return cur.lastrowid

    def lixeira_listar(self):
        """[(lixeira_id, nome, excluido_em)] do mais recente ao mais antigo."""
        return self.conn.execute(
            "SELECT id, nome, excluido_em FROM lixeira ORDER BY id DESC"
        ).fetchall()

    def restaurar_da_lixeira(self, lixeira_id):
        """
        Recria o item (mesmo id, se estiver livre), com favorito e coleções
        que ainda existem. Devolve o id do item restaurado ou None.
        """
        linha = self.conn.execute(
            "SELECT dados FROM lixeira WHERE id=?", (lixeira_id,)
        ).fetchone()

        if linha is None:
            return None

        try:
            pacote = json.loads(linha[0])
            registro = dict(pacote["registro"])
            existentes = {
                c[1] for c in self.conn.execute("PRAGMA table_info(itens)")
            }
            registro = {k: v for k, v in registro.items() if k in existentes}
            item_id = registro.get("id")

            if item_id is not None and self.conn.execute(
                "SELECT 1 FROM itens WHERE id=?", (item_id,)
            ).fetchone():
                registro.pop("id")
                item_id = None

            colunas = list(registro)
            cur = self.conn.execute(
                f"INSERT INTO itens ({', '.join(colunas)}) "
                f"VALUES ({', '.join('?' * len(colunas))})",
                [registro[c] for c in colunas]
            )
            novo_id = cur.lastrowid

            if pacote.get("favorito"):
                self.conn.execute(
                    "INSERT OR IGNORE INTO favoritos (item_id, criado_em) "
                    "VALUES (?, ?)", (novo_id, datetime.now().isoformat())
                )

            for colecao_id in pacote.get("colecoes", []):
                self.conn.execute(
                    "INSERT OR IGNORE INTO colecao_itens "
                    "(colecao_id, item_id, adicionado_em) "
                    "SELECT c.id, ?, ? FROM colecoes c WHERE c.id=?",
                    (novo_id, datetime.now().isoformat(), colecao_id)
                )

            if pacote.get("acompanhamento"):
                self.conn.execute(
                    "INSERT OR REPLACE INTO acompanhamento (item_id, status, "
                    "dropado, dropado_em, ultimo_caminho, ultimo_em) "
                    "VALUES (?, ?, ?, ?, ?, ?)",
                    (novo_id, *pacote["acompanhamento"]))

            for p in pacote.get("progresso") or []:
                self.conn.execute(
                    "INSERT OR REPLACE INTO arquivos_progresso (item_id, "
                    "caminho, primeiro_acesso, ultimo_acesso, vezes, "
                    "assistido_em) VALUES (?, ?, ?, ?, ?, ?)",
                    (novo_id, *p))

            self.conn.execute("DELETE FROM lixeira WHERE id=?", (lixeira_id,))
            self.conn.commit()
            return novo_id
        except (sqlite3.Error, ValueError, KeyError, TypeError):
            self.conn.rollback()
            raise

    def descartar_da_lixeira(self, lixeira_id):
        self.conn.execute("DELETE FROM lixeira WHERE id=?", (lixeira_id,))
        self.conn.commit()

    def limpar_lixeira_antiga(self, dias=LIXEIRA_DIAS_PADRAO):
        limite = datetime.fromtimestamp(
            time.time() - dias * 86400
        ).isoformat()
        self.conn.execute(
            "DELETE FROM lixeira WHERE excluido_em < ?", (limite,)
        )
        self.conn.commit()

    # ----- arquivos de um item, duplicatas e capas -----

    def atualizar_arquivos(self, item_id, arquivos_texto):
        """Troca só a estrutura de grupos/arquivos; nada mais do item."""
        self.conn.execute(
            "UPDATE itens SET arquivos=? WHERE id=?",
            (arquivos_texto, item_id)
        )
        self.conn.commit()

    def mapa_caminhos(self):
        """
        {chave_normalizada: (item_id, nome)} de todos os caminhos já
        cadastrados (comparação própria do sistema operacional).
        """
        mapa = {}

        for item_id, nome, texto in self.conn.execute(
            "SELECT id, nome, arquivos FROM itens"
        ):
            for _, arquivos in decodificar_grupos(texto):
                for _, caminho in arquivos:
                    try:
                        chave = normalizar_caminho_local(caminho)
                    except (OSError, ValueError, RuntimeError):
                        continue

                    mapa.setdefault(chave, (item_id, nome))

        return mapa

    def itens_semelhantes(self, nome, ano=None, ignorar_id=None):
        """
        Itens com o mesmo título normalizado. Se os dois têm ano e eles
        diferem, são obras diferentes e não contam como duplicata.
        """
        chave, ano_nome = chave_titulo(nome)
        ano = ano or ano_nome

        if not chave:
            return []

        encontrados = []

        for item in self.todos():
            if item[0] == ignorar_id:
                continue

            chave_item, ano_item = chave_titulo(item[1])

            if chave_item != chave:
                continue

            if ano and ano_item and ano != ano_item:
                continue

            encontrados.append(item)

        return encontrados

    def capa_em_uso(self, caminho, ignorar_ids=()):
        """True se algum item (fora de ignorar_ids) usa esta imagem."""
        if not caminho:
            return False

        alvo = os.path.normcase(os.path.abspath(caminho))

        for item_id, capa in self.conn.execute(
            "SELECT id, capa FROM itens WHERE capa IS NOT NULL AND capa != ''"
        ):
            if item_id in ignorar_ids:
                continue

            if os.path.normcase(os.path.abspath(capa)) == alvo:
                return True

        return False

    CAMPOS_LOTE = (
        "generos", "palavras_chave", "participantes", "classificacao", "capa"
    )

    @staticmethod
    def _novos_valores_lote(atuais, operacoes):
        """Aplica as operações em memória (usado pela prévia e pela gravação)."""
        novos = dict(atuais)

        for campo in ("generos", "palavras_chave", "participantes"):
            if campo in operacoes:
                modo, valores = operacoes[campo]

                if campo == "generos":
                    valores = [limpar_genero(v) for v in valores]

                novos[campo] = aplicar_operacao_tags(
                    atuais[campo], modo, valores
                )

                if campo == "generos":
                    novos[campo] = limpar_generos(novos[campo])

        if "classificacao" in operacoes:
            modo, valor = operacoes["classificacao"]
            novos["classificacao"] = (
                "" if modo == "limpar" else (valor or "").strip()
            )

        if "capa" in operacoes:
            modo, valor = operacoes["capa"]
            novos["capa"] = None if modo == "remover" else valor

        return novos

    def _linha_lote(self, item_id):
        linha = self.conn.execute(
            "SELECT nome, generos, palavras_chave, participantes, "
            f"{SQL_CLASSIFICACAO}, capa FROM itens WHERE id=?", (item_id,)
        ).fetchone()

        if linha is None:
            return None

        return linha[0], dict(zip(self.CAMPOS_LOTE, linha[1:]))

    def prever_edicao_lote(self, ids, operacoes):
        """[(item_id, nome, campo, antes, depois)] sem gravar nada."""
        mudancas = []

        for item_id in ids:
            achado = self._linha_lote(item_id)

            if achado is None:
                continue

            nome, atuais = achado
            novos = self._novos_valores_lote(atuais, operacoes)

            for campo in self.CAMPOS_LOTE:
                if novos[campo] != atuais[campo]:
                    mudancas.append((
                        item_id, nome, campo,
                        atuais[campo] or "", novos[campo] or ""
                    ))

        return mudancas

    def aplicar_edicao_lote(self, ids, operacoes):
        """
        Aplica as operações a todos os itens numa ÚNICA transação: se algo
        falhar, nada é alterado. `operacoes`:
            {"generos"|"palavras_chave"|"participantes":
                 (modo, [valores])  # modo: acrescentar|substituir|remover
             "classificacao": ("definir", texto) | ("limpar", None),
             "capa": ("definir", caminho) | ("remover", None)}
        Devolve {"afetados", "alterados", "capas_antigas"}.
        """
        capas_antigas = []
        alterados = 0

        try:
            for item_id in ids:
                achado = self._linha_lote(item_id)

                if achado is None:
                    continue

                _, atuais = achado
                novos = self._novos_valores_lote(atuais, operacoes)

                if novos == atuais:
                    continue

                if novos["capa"] != atuais["capa"] and atuais["capa"]:
                    capas_antigas.append(atuais["capa"])

                self.conn.execute(
                    "UPDATE itens SET generos=?, palavras_chave=?, "
                    "participantes=?, classificacao=?, tipo=?, capa=? "
                    "WHERE id=?",
                    (
                        novos["generos"], novos["palavras_chave"],
                        novos["participantes"], novos["classificacao"],
                        novos["classificacao"], novos["capa"], item_id
                    )
                )
                alterados += 1

            self.conn.commit()
        except Exception:
            self.conn.rollback()
            raise

        return {
            "afetados": len(ids), "alterados": alterados,
            "capas_antigas": capas_antigas
        }

    def _versao_dados(self):
        """
        Muda sempre que o conteúdo do banco muda: total_changes cobre as
        escritas desta conexão e data_version, as de outras conexões.
        """
        versao = self.conn.execute("PRAGMA data_version").fetchone()[0]
        return (self.conn.total_changes, versao)

    def todos(self):
        # Usado a cada tecla digitada (sugestões), a cada recomendação e a
        # cada volta à lista. Só relê o banco quando algo mudou.
        versao = self._versao_dados()

        if self._cache_todos is None or self._cache_todos[0] != versao:
            linhas = self.conn.execute(
                f"SELECT {self.CAMPOS_CARD} FROM itens "
                "ORDER BY nome COLLATE NOCASE"
            ).fetchall()
            self._cache_todos = (versao, linhas)

        return list(self._cache_todos[1])

    def caminhos_cadastrados(self):
        """
        Caminhos de arquivos e pastas de todos os itens.

        O campo 'arquivos' guarda os grupos codificados; os nomes dos
        grupos são só rótulos, não caminhos físicos.

        Deve ser chamado na thread principal (dona da conexão SQLite). A
        análise do disco recebe uma cópia dos dados.
        """
        caminhos = set()

        for (texto,) in self.conn.execute("SELECT arquivos FROM itens"):
            for _, arquivos in decodificar_grupos(texto):
                for _, caminho in arquivos:
                    if caminho and caminho.strip():
                        caminhos.add(caminho.strip())

        return tuple(caminhos)

    def buscar(self, termo):
        termo_norm = " ".join((termo or "").split()).casefold()
        termo_like = f"%{normalizar_texto(termo)}%"

        # Um único norm() por linha, sobre os campos unidos por um
        # separador que o usuário não digita (char(31)).
        linhas = self.conn.execute(f"""
            SELECT {self.CAMPOS_CARD}, classificacao FROM itens
            WHERE norm(
                COALESCE(nome, '') || char(31) ||
                COALESCE(palavras_chave, '') || char(31) ||
                COALESCE(generos, '') || char(31) ||
                COALESCE(participantes, '') || char(31) ||
                COALESCE(tipo, '') || char(31) ||
                COALESCE(diretor, '') || char(31) ||
                COALESCE(estudio, '')
            ) LIKE ?
            ORDER BY nome COLLATE NOCASE
        """, (termo_like,)).fetchall()

        def prioritario(linha):
            valor = " ".join((linha[6] or "").split()).casefold()
            return bool(termo_norm) and valor == termo_norm

        return (
            [linha[:6] for linha in linhas if prioritario(linha)]
            + [linha[:6] for linha in linhas if not prioritario(linha)]
        )

    def buscar_por_genero(self, genero):
        """Itens que têm exatamente este gênero (sem caixa/acentos)."""
        alvo = normalizar_texto(genero)

        if not alvo:
            return []

        return [
            item for item in self.todos()
            if alvo in chaves_tags(item[5])
        ]

    def buscar_por_termo_exato(self, termo):
        alvo = (termo or "").strip().casefold()

        if not alvo:
            return []

        linhas = self.conn.execute(
            f"SELECT {self.CAMPOS_CARD}, participantes, diretor, estudio, "
            "tipo FROM itens"
        ).fetchall()

        resultado = []

        for linha in linhas:
            tags = {
                tag.casefold()
                for campo in linha[4:10]
                for tag in partes_tags(campo)
            }

            if alvo in tags:
                resultado.append(linha[:6])

        return sorted(resultado, key=lambda item: (item[1] or "").casefold())

    def obter(self, item_id):
        return self.conn.execute(
            f"SELECT {self.CAMPOS_CARD}, participantes FROM itens WHERE id=?",
            (item_id,)
        ).fetchone()

    def obter_card(self, item_id):
        return self.conn.execute(
            f"SELECT {self.CAMPOS_CARD} FROM itens WHERE id=?",
            (item_id,)
        ).fetchone()

    def obter_acessados(self, item_id):
        linha = self.conn.execute(
            "SELECT acessados FROM itens WHERE id=?", (item_id,)
        ).fetchone()
        return decodificar_acessados(linha[0] if linha and linha[0] else "")

    def obter_extras(self, item_id):
        """Campos extras do item em UMA consulta (dict; acessados já em set)."""
        campos = (
            "participantes", "classificacao", "sinopse", "acessados",
            "tipo", "diretor", "estudio"
        )
        linha = self.conn.execute(
            f"SELECT {', '.join(campos)} FROM itens WHERE id=?", (item_id,)
        ).fetchone() or ()

        valores = (list(linha) + [None] * len(campos))[:len(campos)]
        extras = {c: (v or "") for c, v in zip(campos, valores)}
        extras["acessados"] = decodificar_acessados(extras["acessados"])
        # Fonte única: o formulário e a tela de detalhes veem o mesmo valor.
        extras["tipo"] = extras["classificacao"] = (
            extras["tipo"].strip() or extras["classificacao"].strip())
        return extras

    def classificacoes_por_id(self):
        """{id: classificação} de todos os itens, em uma única consulta."""
        return {
            item_id: (texto or "").strip()
            for item_id, texto in self.conn.execute(
                f"SELECT id, {SQL_CLASSIFICACAO} FROM itens"
            )
        }

    def marcar_acessado(self, item_id, caminho, quando=None):
        """
        Registra que o arquivo foi ABERTO (histórico técnico). Não marca
        como assistido nem muda o estado do item. Grava: a coluna legada
        `acessados`, `ultimo_acesso` do item, a data/contagem do arquivo e
        o «último arquivo aberto» do item.
        """
        agora = quando or datetime.now().isoformat()
        acessados = self.obter_acessados(item_id)
        acessados.add(caminho)

        self.conn.execute(
            "UPDATE itens SET acessados=?, ultimo_acesso=? WHERE id=?",
            (codificar_acessados(acessados), agora, item_id)
        )
        self.conn.execute("""
            INSERT INTO arquivos_progresso
                (item_id, caminho, primeiro_acesso, ultimo_acesso, vezes)
            VALUES (?, ?, ?, ?, 1)
            ON CONFLICT(item_id, caminho) DO UPDATE SET
                ultimo_acesso=excluded.ultimo_acesso,
                primeiro_acesso=COALESCE(primeiro_acesso,
                                         excluded.primeiro_acesso),
                vezes=vezes + 1
        """, (item_id, caminho, agora, agora))
        self._atualizar_acompanhamento(
            item_id, ultimo_caminho=caminho, ultimo_em=agora)
        self.conn.commit()
        return acessados

    def _atualizar_acompanhamento(self, item_id, **campos):
        """Upsert dos campos informados em `acompanhamento` (sem commit)."""
        permitidos = {
            "status", "dropado", "dropado_em", "ultimo_caminho", "ultimo_em"
        }
        campos = {k: v for k, v in campos.items() if k in permitidos}
        campos["atualizado_em"] = datetime.now().isoformat()

        self.conn.execute(
            "INSERT OR IGNORE INTO acompanhamento (item_id) VALUES (?)",
            (item_id,)
        )
        colunas = ", ".join(f"{k}=?" for k in campos)
        self.conn.execute(
            f"UPDATE acompanhamento SET {colunas} WHERE item_id=?",
            (*campos.values(), item_id)
        )

    def obter_acompanhamento(self, item_id):
        """
        {status, dropado, ultimo_caminho, ultimo_em, arquivos:{caminho:
        {primeiro, ultimo, vezes, assistido_em}}, assistidos:set}.
        Itens sem registro v5 devolvem valores vazios (histórico antigo).
        """
        linha = self.conn.execute(
            "SELECT status, dropado, ultimo_caminho, ultimo_em "
            "FROM acompanhamento WHERE item_id=?", (item_id,)
        ).fetchone() or (None, 0, None, None)
        status = linha[0] if linha[0] in STATUS_VALIDOS else None
        arquivos = {}

        for caminho, primeiro, ultimo, vezes, assistido in self.conn.execute(
            "SELECT caminho, primeiro_acesso, ultimo_acesso, vezes, "
            "assistido_em FROM arquivos_progresso WHERE item_id=?",
            (item_id,)
        ):
            arquivos[caminho] = {
                "primeiro": primeiro, "ultimo": ultimo,
                "vezes": vezes or 0, "assistido_em": assistido
            }

        return {
            "status": status,
            "dropado": bool(linha[1]),
            "ultimo_caminho": linha[2] or "",
            "ultimo_em": linha[3] or "",
            "arquivos": arquivos,
            "assistidos": {
                c for c, d in arquivos.items() if d["assistido_em"]
            },
        }

    def definir_status(self, item_id, status):
        """Estado manual do item; None volta ao automático."""
        if status is not None and status not in STATUS_VALIDOS:
            raise ValueError("Estado inválido.")

        self._atualizar_acompanhamento(item_id, status=status)
        self.conn.commit()

    def definir_drop(self, item_id, dropado):
        """Item em drop sai de «Continuar»; o histórico é mantido."""
        self._atualizar_acompanhamento(
            item_id, dropado=1 if dropado else 0,
            dropado_em=datetime.now().isoformat() if dropado else None
        )
        self.conn.commit()

    def marcar_assistido(self, item_id, caminho, assistido=True):
        """Marcação explícita do usuário (independente de ter aberto)."""
        agora = datetime.now().isoformat()
        self.conn.execute(
            "INSERT OR IGNORE INTO arquivos_progresso (item_id, caminho) "
            "VALUES (?, ?)", (item_id, caminho)
        )
        self.conn.execute(
            "UPDATE arquivos_progresso SET assistido_em=? "
            "WHERE item_id=? AND caminho=?",
            (agora if assistido else None, item_id, caminho)
        )
        self.conn.commit()

    def resetar_progresso(self, item_id, caminhos=None):
        """
        Redefine o progresso. `caminhos=None`: item inteiro (acessados,
        marcas, datas, último arquivo, estado manual, drop e «Continuar»).
        Com `caminhos`: só esses arquivos (um grupo). Nunca toca nos
        arquivos do disco.
        """
        acessados = self.obter_acessados(item_id)

        if caminhos is None:
            self.conn.execute(
                "UPDATE itens SET acessados='', ultimo_acesso=NULL "
                "WHERE id=?", (item_id,))
            self.conn.execute(
                "DELETE FROM arquivos_progresso WHERE item_id=?", (item_id,))
            self.conn.execute(
                "DELETE FROM acompanhamento WHERE item_id=?", (item_id,))
            self.conn.commit()
            return set()

        caminhos = set(caminhos)
        acessados -= caminhos
        self.conn.execute(
            "UPDATE itens SET acessados=? WHERE id=?",
            (codificar_acessados(acessados), item_id))
        self.conn.executemany(
            "DELETE FROM arquivos_progresso WHERE item_id=? AND caminho=?",
            [(item_id, c) for c in caminhos])
        atual = self.conn.execute(
            "SELECT ultimo_caminho FROM acompanhamento WHERE item_id=?",
            (item_id,)).fetchone()

        if atual and atual[0] in caminhos:
            # O «último arquivo» passa a ser o aberto mais recentemente
            # entre os que sobraram (ou nenhum).
            resto = self.conn.execute(
                "SELECT caminho, ultimo_acesso FROM arquivos_progresso "
                "WHERE item_id=? AND ultimo_acesso IS NOT NULL "
                "ORDER BY ultimo_acesso DESC LIMIT 1", (item_id,)
            ).fetchone()
            self._atualizar_acompanhamento(
                item_id, ultimo_caminho=resto[0] if resto else None,
                ultimo_em=resto[1] if resto else None)

        self.conn.commit()
        return acessados

    def resetar_acessados_de(self, item_id, caminhos_a_remover):
        """Compatível com o nome antigo: reseta os arquivos informados."""
        return self.resetar_progresso(item_id, caminhos_a_remover)

    def itens_continuar(self, limite=15):
        """
        Itens iniciados e ainda não terminados, do acesso mais recente ao
        mais antigo. Vale para itens com pastas e com arquivos diretos.
        Ficam de fora: em drop, «Concluído» ou «Não iniciado» (manual), sem
        nenhum arquivo aberto/assistido, ou com todos os arquivos feitos
        (vários arquivos). Um item de arquivo único só sai por
        «Concluído»/drop/assistido marcado.
        """
        linhas = self.conn.execute(f"""
            SELECT {self.CAMPOS_CARD}, acessados, ultimo_acesso
            FROM itens
            WHERE ultimo_acesso IS NOT NULL
            ORDER BY ultimo_acesso DESC
        """).fetchall()
        acomp = {
            i: (st, dr) for i, st, dr in self.conn.execute(
                "SELECT item_id, status, dropado FROM acompanhamento")
        }
        marcas = {}

        for i, c in self.conn.execute(
            "SELECT item_id, caminho FROM arquivos_progresso "
            "WHERE assistido_em IS NOT NULL"
        ):
            marcas.setdefault(i, set()).add(c)

        resultado = []

        for linha in linhas:
            status, dropado = acomp.get(linha[0], (None, 0))

            if dropado or status in (STATUS_CONCLUIDO, STATUS_NAO_INICIADO):
                continue

            grupos = decodificar_grupos(linha[2])
            acessados = decodificar_acessados(linha[6])
            prog = calcular_progresso(grupos, acessados, marcas.get(linha[0], ()))

            if not prog["total"] or not prog["feitos"]:
                continue

            terminou = prog["completo"] and (
                prog["total"] >= 2 or prog["marcados"] > 0)

            if terminou and status != STATUS_EM_ANDAMENTO:
                continue

            resultado.append(linha[:6])

            if len(resultado) >= limite:
                break

        return resultado

    def _tags_existentes(self, campo):
        if campo not in {
            "palavras_chave", "generos", "participantes",
            "tipo", "diretor", "estudio"
        }:
            raise ValueError("Campo não permitido.")

        tags = set()

        for (texto,) in self.conn.execute(f"SELECT {campo} FROM itens"):
            tags.update(partes_tags(texto))

        return sorted(tags, key=str.casefold)

    def palavras_chave_existentes(self):
        return self._tags_existentes("palavras_chave")

    def generos_existentes(self):
        return self._tags_existentes("generos")

    def participantes_existentes(self):
        return self._tags_existentes("participantes")

    def diretores_existentes(self):
        return self._tags_existentes("diretor")

    def estudios_existentes(self):
        return self._tags_existentes("estudio")

    def tipos_mais_usados(self):
        """Tipos já cadastrados, do mais ao menos usado (sem repetir caixa)."""
        contagem = {}

        for (texto,) in self.conn.execute("SELECT tipo FROM itens"):
            valor = " ".join((texto or "").split())

            if valor:
                chave = valor.casefold()
                nome, qtd = contagem.get(chave, (valor, 0))
                contagem[chave] = (nome, qtd + 1)

        ordenados = sorted(
            contagem.values(),
            key=lambda par: (-par[1], normalizar_texto(par[0]))
        )
        return [nome for nome, _ in ordenados]

    def classificacoes_existentes(self):
        """
        Classificações sem repetir por caixa, acento ou plural simples
        («Anime» e «Animes» são a mesma linha). Mostra a grafia mais usada;
        no empate, a mais longa (o plural).
        """
        grafias = {}

        for (texto,) in self.conn.execute(
            f"SELECT {SQL_CLASSIFICACAO} FROM itens"):
            valor = " ".join((texto or "").split())

            if valor:
                contagem = grafias.setdefault(chave_classificacao(valor), {})
                contagem[valor] = contagem.get(valor, 0) + 1

        escolhidas = [
            max(c.items(), key=lambda kv: (kv[1], len(kv[0]), kv[0]))[0]
            for c in grafias.values()
        ]
        return sorted(escolhidas, key=str.casefold)

    def sugestoes(self, termo, limite=5):
        alvo = (termo or "").strip().casefold()

        if not alvo:
            return []

        resultados = []

        for item in self.todos():
            if alvo in (item[1] or "").casefold():
                resultados.append(("item", item))

            if len(resultados) >= limite:
                return resultados

        for genero in self.generos_existentes():
            if alvo in genero.casefold():
                resultados.append(("genero", genero))

            if len(resultados) >= limite:
                break

        return resultados[:limite]

    def recomendados(self, item_id, palavras_chave, generos, limite=10):
        tags = {
            tag.casefold()
            for texto in (palavras_chave, generos)
            for tag in partes_tags(texto)
        }

        if not tags:
            return []

        pontuados = []

        for item in self.todos():
            if item[0] == item_id:
                continue

            outras = {
                tag.casefold()
                for texto in (item[4], item[5])
                for tag in partes_tags(texto)
            }

            pontos = len(tags & outras)

            if pontos:
                pontuados.append((pontos, item))

        pontuados.sort(key=lambda entrada: -entrada[0])
        return [item for _, item in pontuados[:limite]]

    def mesmos_participantes(self, item_id, participantes, limite=10):
        tags = {tag.casefold() for tag in partes_tags(participantes)}

        if not tags:
            return []

        linhas = self.conn.execute(
            f"SELECT {self.CAMPOS_CARD}, participantes FROM itens WHERE id != ?",
            (item_id,)
        ).fetchall()

        pontuados = []

        for linha in linhas:
            outras = {tag.casefold() for tag in partes_tags(linha[6])}
            pontos = len(tags & outras)

            if pontos:
                pontuados.append((pontos, linha[:6]))

        pontuados.sort(key=lambda entrada: -entrada[0])
        return [item for _, item in pontuados[:limite]]

    # ----- preferências persistentes -----

    def obter_preferencia(self, chave, padrao=None):
        linha = self.conn.execute(
            "SELECT valor FROM preferencias WHERE chave=?", (chave,)
        ).fetchone()

        return linha[0] if linha and linha[0] is not None else padrao

    def definir_preferencia(self, chave, valor):
        self.conn.execute(
            "INSERT INTO preferencias (chave, valor) VALUES (?, ?) "
            "ON CONFLICT(chave) DO UPDATE SET valor=excluded.valor",
            (chave, str(valor))
        )
        self.conn.commit()

    # ----- favoritos -----

    def favoritos_ids(self):
        return {
            linha[0]
            for linha in self.conn.execute("SELECT item_id FROM favoritos")
        }

    def eh_favorito(self, item_id):
        return self.conn.execute(
            "SELECT 1 FROM favoritos WHERE item_id=?", (item_id,)
        ).fetchone() is not None

    def definir_favorito(self, item_id, favorito):
        """Marca/desmarca. Ignora ids que não existem mais."""
        if favorito:
            self.conn.execute(
                "INSERT OR IGNORE INTO favoritos (item_id, criado_em) "
                "SELECT id, ? FROM itens WHERE id=?",
                (datetime.now().isoformat(), item_id)
            )
        else:
            self.conn.execute(
                "DELETE FROM favoritos WHERE item_id=?", (item_id,)
            )

        self.conn.commit()
        return self.eh_favorito(item_id)

    def alternar_favorito(self, item_id):
        """Inverte o estado e devolve o novo (True = favorito)."""
        return self.definir_favorito(item_id, not self.eh_favorito(item_id))

    # ----- coleções -----

    @staticmethod
    def _nome_colecao_valido(nome):
        nome = " ".join((nome or "").split())

        if not nome:
            raise ValueError("Informe um nome para a coleção.")

        if len(nome) > 80:
            raise ValueError("O nome da coleção pode ter até 80 caracteres.")

        return nome

    def _colecao_com_nome(self, nome, ignorar_id=None):
        """Id de coleção existente com esse nome (sem caixa/acentos)."""
        alvo = normalizar_texto(nome)

        for colecao_id, existente in self.conn.execute(
            "SELECT id, nome FROM colecoes"
        ):
            if colecao_id != ignorar_id and normalizar_texto(existente) == alvo:
                return colecao_id

        return None

    def criar_colecao(self, nome):
        nome = self._nome_colecao_valido(nome)

        if self._colecao_com_nome(nome) is not None:
            raise ValueError(f"Já existe uma coleção chamada “{nome}”.")

        cur = self.conn.execute(
            "INSERT INTO colecoes (nome, criado_em) VALUES (?, ?)",
            (nome, datetime.now().isoformat())
        )
        self.conn.commit()
        return cur.lastrowid

    def renomear_colecao(self, colecao_id, nome):
        nome = self._nome_colecao_valido(nome)

        if self._colecao_com_nome(nome, ignorar_id=colecao_id) is not None:
            raise ValueError(f"Já existe uma coleção chamada “{nome}”.")

        self.conn.execute(
            "UPDATE colecoes SET nome=? WHERE id=?", (nome, colecao_id)
        )
        self.conn.commit()

    def excluir_colecao(self, colecao_id):
        """Apaga só a coleção e as associações; os itens permanecem."""
        try:
            self.conn.execute(
                "DELETE FROM colecao_itens WHERE colecao_id=?", (colecao_id,)
            )
            self.conn.execute(
                "DELETE FROM colecoes WHERE id=?", (colecao_id,)
            )
            self.conn.commit()
        except sqlite3.Error:
            self.conn.rollback()
            raise

    def colecoes(self):
        """[(id, nome, quantidade_de_itens)] em ordem alfabética."""
        linhas = self.conn.execute("""
            SELECT c.id, c.nome, COUNT(ci.item_id)
            FROM colecoes c
            LEFT JOIN colecao_itens ci ON ci.colecao_id = c.id
            GROUP BY c.id
        """).fetchall()

        return sorted(linhas, key=lambda l: normalizar_texto(l[1]))

    def obter_colecao(self, colecao_id):
        return self.conn.execute(
            "SELECT id, nome FROM colecoes WHERE id=?", (colecao_id,)
        ).fetchone()

    def colecoes_do_item(self, item_id):
        """[(id, nome)] das coleções que contêm o item."""
        linhas = self.conn.execute("""
            SELECT c.id, c.nome FROM colecoes c
            JOIN colecao_itens ci ON ci.colecao_id = c.id
            WHERE ci.item_id=?
        """, (item_id,)).fetchall()

        return sorted(linhas, key=lambda l: normalizar_texto(l[1]))

    def adicionar_item_colecao(self, colecao_id, item_id):
        self.conn.execute(
            "INSERT OR IGNORE INTO colecao_itens "
            "(colecao_id, item_id, adicionado_em) "
            "SELECT c.id, i.id, ? FROM colecoes c, itens i "
            "WHERE c.id=? AND i.id=?",
            (datetime.now().isoformat(), colecao_id, item_id)
        )
        self.conn.commit()

    def remover_item_colecao(self, colecao_id, item_id):
        self.conn.execute(
            "DELETE FROM colecao_itens WHERE colecao_id=? AND item_id=?",
            (colecao_id, item_id)
        )
        self.conn.commit()

    def definir_colecoes_do_item(self, item_id, colecao_ids):
        """Deixa o item exatamente nas coleções indicadas (uma transação)."""
        desejadas = set(colecao_ids)
        atuais = {c for c, _ in self.colecoes_do_item(item_id)}

        try:
            for colecao_id in atuais - desejadas:
                self.conn.execute(
                    "DELETE FROM colecao_itens "
                    "WHERE colecao_id=? AND item_id=?",
                    (colecao_id, item_id)
                )

            agora = datetime.now().isoformat()

            for colecao_id in desejadas - atuais:
                self.conn.execute(
                    "INSERT OR IGNORE INTO colecao_itens "
                    "(colecao_id, item_id, adicionado_em) "
                    "SELECT c.id, i.id, ? FROM colecoes c, itens i "
                    "WHERE c.id=? AND i.id=?",
                    (agora, colecao_id, item_id)
                )

            self.conn.commit()
        except sqlite3.Error:
            self.conn.rollback()
            raise

    # ----- dados para filtrar e ordenar -----

    def metadados_navegacao(self):
        """
        {id: MetaItem} de todos os itens em poucas consultas (nada de uma
        consulta por card). Reaproveitado enquanto o banco não mudar.
        """
        versao = self._versao_dados()

        if self._cache_meta is not None and self._cache_meta[0] == versao:
            return self._cache_meta[1]

        favoritos = self.favoritos_ids()
        colecoes = {}

        for colecao_id, item_id in self.conn.execute(
            "SELECT colecao_id, item_id FROM colecao_itens"
        ):
            colecoes.setdefault(item_id, set()).add(colecao_id)

        meta = {}

        for (
            item_id, nome, generos, participantes, classificacao,
            acessados, ultimo_acesso, criado_em
        ) in self.conn.execute(
            "SELECT id, nome, generos, participantes, "
            f"{SQL_CLASSIFICACAO}, "
            "acessados, ultimo_acesso, criado_em FROM itens"
        ):
            meta[item_id] = MetaItem(
                nome_chave=normalizar_texto(nome),
                generos=chaves_tags(generos),
                participantes=chaves_tags(participantes),
                classificacao=chave_classificacao(classificacao),
                acessado=bool(ultimo_acesso) or bool(
                    (acessados or "").strip()
                ),
                ultimo_acesso=ultimo_acesso or "",
                criado_em=criado_em or "",
                favorito=item_id in favoritos,
                colecoes=frozenset(colecoes.get(item_id, ()))
            )

        self._cache_meta = (versao, meta)
        return meta

    def participantes_por_nome(self):
        """Nomes de participantes sem repetir por caixa/acentos."""
        return self._tags_unicas("participantes")

    def generos_unicos(self):
        return self._tags_unicas("generos")

    def _tags_unicas(self, campo):
        vistos = {}

        for tag in self._tags_existentes(campo):
            vistos.setdefault(normalizar_texto(tag), tag)

        return sorted(vistos.values(), key=normalizar_texto)

    def classificacoes_unicas(self):
        return sorted(self.classificacoes_existentes(), key=normalizar_texto)

    def fechar(self):
        self.conn.close()


# ---------- Filtros e ordenação (lógica pura, sem Tk nem SQL) ----------

@dataclass
class FiltrosNavegacao:
    """Filtros cumulativos: o item precisa satisfazer todos os ativos."""
    genero: Optional[str] = None
    participante: Optional[str] = None
    classificacao: Optional[str] = None
    acesso: str = ACESSO_TODOS
    so_favoritos: bool = False
    colecao_id: Optional[int] = None

    def ativos(self):
        return [
            nome for nome, ativo in (
                ("genero", bool(self.genero)),
                ("participante", bool(self.participante)),
                ("classificacao", bool(self.classificacao)),
                ("acesso", self.acesso != ACESSO_TODOS),
                ("favoritos", self.so_favoritos),
                ("colecao", self.colecao_id is not None),
            ) if ativo
        ]

    def algum_ativo(self):
        return bool(self.ativos())

    def limpar(self):
        self.genero = None
        self.participante = None
        self.classificacao = None
        self.acesso = ACESSO_TODOS
        self.so_favoritos = False
        self.colecao_id = None


def filtrar_itens(itens, meta, filtros):
    """
    Mantém só os itens que satisfazem todos os filtros. Gênero,
    participante e classificação comparam o valor COMPLETO (sem caixa
    nem acentos), nunca um pedaço do texto.
    """
    if not filtros.algum_ativo():
        return list(itens)

    genero = normalizar_texto(filtros.genero) if filtros.genero else None
    participante = (
        normalizar_texto(filtros.participante)
        if filtros.participante else None
    )
    classificacao = (
        chave_classificacao(filtros.classificacao)
        if filtros.classificacao else None
    )

    resultado = []

    for item in itens:
        m = meta.get(item[0])

        if m is None:
            continue

        if genero is not None and genero not in m.generos:
            continue

        if participante is not None and participante not in m.participantes:
            continue

        if classificacao is not None and m.classificacao != classificacao:
            continue

        if filtros.acesso == ACESSO_NUNCA and m.acessado:
            continue

        if filtros.acesso == ACESSO_JA and not m.acessado:
            continue

        if filtros.so_favoritos and not m.favorito:
            continue

        if (
            filtros.colecao_id is not None
            and filtros.colecao_id not in m.colecoes
        ):
            continue

        resultado.append(item)

    return resultado


def _chave_aleatoria(item_id, semente):
    # Determinística para (semente, id): a mesma semente mantém a ordem.
    return zlib.crc32(f"{semente}:{item_id}".encode("ascii"))


def ordenar_itens(itens, meta, ordem, semente=0):
    """
    Ordena sem alterar a lista original. Todo critério desempata por
    nome e depois por id, então o resultado é sempre determinístico.
    """
    vazio = MetaItem("", frozenset(), frozenset(), "", False, "", "", False,
                     frozenset())

    def m(item):
        return meta.get(item[0], vazio)

    def por_nome(item):
        return (m(item).nome_chave, item[0])

    itens = list(itens)

    if ordem == "nome_desc":
        return sorted(itens, key=por_nome, reverse=True)

    if ordem == "recentes":
        # Itens antigos sem data (criado_em vazio) ficam por último; o id
        # (crescente com o cadastro) desempata.
        return sorted(
            itens, key=lambda i: (m(i).criado_em, i[0]), reverse=True
        )

    if ordem == "acessados_recentes":
        acessados = [i for i in itens if m(i).acessado]
        nunca = [i for i in itens if not m(i).acessado]
        acessados.sort(key=lambda i: (m(i).ultimo_acesso, i[0]), reverse=True)
        nunca.sort(key=por_nome)
        return acessados + nunca

    if ordem == "nunca_primeiro":
        nunca = [i for i in itens if not m(i).acessado]
        acessados = [i for i in itens if m(i).acessado]
        nunca.sort(key=por_nome)
        # Depois, os acessados há mais tempo (os que mais pedem retorno).
        acessados.sort(key=lambda i: (m(i).ultimo_acesso, i[0]))
        return nunca + acessados

    if ordem == "favoritos_primeiro":
        return sorted(
            itens, key=lambda i: (not m(i).favorito,) + por_nome(i)
        )

    if ordem == "aleatoria":
        return sorted(
            itens, key=lambda i: (_chave_aleatoria(i[0], semente), i[0])
        )

    return sorted(itens, key=por_nome)


def aplicar_navegacao(itens, meta, filtros, ordem, semente=0):
    """Filtros cumulativos + ordenação sobre os itens da busca atual."""
    return ordenar_itens(
        filtrar_itens(itens, meta, filtros), meta, ordem, semente
    )


# ---------- Abertura de arquivos ----------

def _avisar_falha_abertura(titulo, mensagem):
    """Falha ao abrir: aviso discreto (toast); sem janela, diálogo clássico."""
    if notificar(mensagem, "erro", chave="falha_abrir") is None:
        messagebox.showerror(titulo, mensagem)


def abrir_caminho(caminho):
    if not os.path.exists(caminho):
        _avisar_falha_abertura(
            "Erro", "Não foi possível localizar este arquivo."
        )
        return False

    try:
        sistema = platform.system()

        if sistema == "Windows":
            os.startfile(caminho)
        elif sistema == "Darwin":
            subprocess.run(["open", caminho], check=True)
        else:
            subprocess.run(["xdg-open", caminho], check=True)

        return True
    except Exception as erro:
        _avisar_falha_abertura(
            "Erro ao abrir", f"Não foi possível abrir o arquivo: {erro}"
        )
        return False


# ---------- Localização de pastas não cadastradas ----------

def preparar_caminho_local(caminho):
    """
    Produz um Path absoluto, sem consultar ou modificar o disco.

    Caminhos relativos são interpretados a partir da pasta do programa.
    No Windows, barras normais e invertidas são equivalentes.

    A normalização é lexical: não resolve links simbólicos/junções,
    evitando consultas extras a unidades ou compartilhamentos.
    """
    texto = os.fspath(caminho).strip()

    if not texto:
        raise ValueError("O caminho está vazio.")

    if "\x00" in texto:
        raise ValueError("O caminho contém um caractere inválido.")

    if os.name == "nt":
        texto = texto.replace("/", "\\")

    path = Path(texto).expanduser()

    if not path.is_absolute():
        path = Path(caminho_base()) / path

    return Path(os.path.abspath(os.path.normpath(os.fspath(path))))


def normalizar_caminho_local(caminho):
    """
    Chave de comparação dos caminhos (str; não consulta o disco).

    Caminhos relativos partem da pasta do programa. normpath normaliza
    separadores, '.' e '..'; normcase ignora maiúsculas/minúsculas e
    normaliza barras no Windows (em Linux/macOS mantém a caixa).

    Usa só os.path: a busca normaliza todos os caminhos do catálogo, e
    criar um Path para cada um é bem mais lento.
    """
    texto = os.fspath(caminho).strip()

    if not texto:
        raise ValueError("O caminho está vazio.")

    if "\x00" in texto:
        raise ValueError("O caminho contém um caractere inválido.")

    if os.name == "nt":
        texto = texto.replace("/", "\\")

    texto = os.path.expanduser(texto)

    if not os.path.isabs(texto):
        texto = os.path.join(caminho_base(), texto)

    return os.path.normcase(os.path.abspath(texto))


# Pastas que existem na raiz de uma unidade do Windows e nunca são conteúdo.
PASTAS_DE_SISTEMA = {"$recycle.bin", "system volume information"}


def localizar_pastas_nao_cadastradas(
    diretorio_raiz,
    caminhos_cadastrados,
    considerar_conteudo=False,
    cancelamento=None
):
    """
    Analisa exclusivamente os diretórios filhos imediatos da raiz.

    Correspondência padrão:
        caminho da pasta == caminho armazenado no catálogo.

    Com considerar_conteudo=True:
        também considera representada a pasta que contém um caminho
        cadastrado em qualquer nível abaixo dela.

    Nenhuma subpasta é percorrida no disco. Para cada caminho cadastrado
    guarda-se apenas o primeiro nível abaixo da raiz (custo linear no
    tamanho do catálogo, sem montar o conjunto de todos os ancestrais).
    Pastas de sistema (lixeira, System Volume Information) são ignoradas.

    A função não usa Tkinter nem SQLite e pode rodar em uma thread.
    """
    resultado = {
        "pastas": [],
        "total_pastas": 0,
        "cadastradas": 0,
        "avisos": [],
        "erro": None,
        "cancelado": False
    }

    def foi_cancelado():
        return cancelamento is not None and cancelamento.is_set()

    try:
        raiz = preparar_caminho_local(diretorio_raiz)

        # stat permite distinguir falhas de acesso de uma pasta ausente.
        if not stat.S_ISDIR(raiz.stat().st_mode):
            raise NotADirectoryError(
                f"O caminho selecionado não é uma pasta: {raiz}"
            )

        raiz_str = os.fspath(raiz)
        prefixo = os.path.normcase(raiz_str)

        if not prefixo.endswith(os.sep):
            prefixo += os.sep

        # Nomes (normalizados) das pastas imediatas já presentes no catálogo.
        registradas = set()

        for caminho in caminhos_cadastrados:
            if foi_cancelado():
                resultado["cancelado"] = True
                return resultado

            try:
                chave = normalizar_caminho_local(caminho)
            except (OSError, ValueError, RuntimeError) as erro:
                resultado["avisos"].append(
                    f"Caminho cadastrado ignorado: {caminho}\n{erro}"
                )
                continue

            if not chave.startswith(prefixo):
                continue

            primeiro, separador, _ = chave[len(prefixo):].partition(os.sep)

            # Sem separador: é a própria pasta filha. Com separador: é algo
            # dentro dela (só vale se o usuário pediu para considerar).
            if primeiro and (considerar_conteudo or not separador):
                registradas.add(primeiro)

        # scandir informa se é pasta sem um stat extra por entrada, o que
        # pesa em unidades de rede. is_dir() segue links, como o stat fazia.
        with os.scandir(raiz_str) as entradas:
            for entrada in entradas:
                if foi_cancelado():
                    resultado["cancelado"] = True
                    return resultado

                try:
                    if not entrada.is_dir():
                        continue
                except OSError as erro:
                    resultado["avisos"].append(
                        f"Não foi possível verificar: {entrada.path}\n{erro}"
                    )
                    continue

                if entrada.name.casefold() in PASTAS_DE_SISTEMA:
                    continue

                resultado["total_pastas"] += 1

                if os.path.normcase(entrada.name) in registradas:
                    resultado["cadastradas"] += 1
                else:
                    resultado["pastas"].append(entrada.path)

        resultado["pastas"].sort(
            key=lambda c: (os.path.basename(c).casefold(), c)
        )

    except FileNotFoundError:
        resultado["erro"] = (
            "O diretório não existe ou a unidade está indisponível."
        )
    except PermissionError:
        resultado["erro"] = (
            "Permissão insuficiente para acessar o diretório selecionado."
        )
    except NotADirectoryError as erro:
        resultado["erro"] = str(erro)
    except (OSError, ValueError, RuntimeError) as erro:
        resultado["erro"] = (
            f"Não foi possível analisar o diretório:\n{erro}"
        )

    return resultado


# ---------- Backup, exportação e restauração ----------

class ErroBackup(Exception):
    """Falha de backup/restauração com mensagem pronta para o usuário."""


def _mensagem_os(erro):
    if isinstance(erro, OSError) and getattr(erro, "errno", None) in (28, 122):
        return "Sem espaço em disco. Libere espaço e tente novamente."
    return str(erro)


def _nome_unico(caminho):
    """Acrescenta -1, -2... até o nome não existir (nunca sobrescreve)."""
    base, ext = os.path.splitext(caminho)
    candidato, n = caminho, 1

    while os.path.exists(candidato):
        candidato = f"{base}-{n}{ext}"
        n += 1

    return candidato


class GerenciadorBackup:
    """
    Backups do banco (API de backup do SQLite, consistente com o app
    aberto), pacote ZIP (banco + capas, SEM os arquivos de mídia) e
    restauração validada, tudo-ou-nada.
    """

    PREFIXO_AUTO = "auto-"

    def __init__(self, banco, pasta_capas=PASTA_CAPAS):
        self.banco = banco
        self.pasta = banco.pasta_backups
        self.pasta_capas = pasta_capas

    # ----- backups do banco -----

    def criar_backup(self, motivo="manual", origem=None):
        """
        Devolve o caminho do backup criado (nome único, escrita atômica).
        `origem` permite usar outra conexão (ex.: numa thread).
        """
        motivo = re.sub(r"[^a-z0-9-]+", "-", motivo.lower()).strip("-") or "manual"
        carimbo = datetime.now().strftime("%Y%m%d-%H%M%S")
        destino = None

        try:
            os.makedirs(self.pasta, exist_ok=True)
            destino = _nome_unico(
                os.path.join(self.pasta, f"{motivo}-{carimbo}.db")
            )
            copia = sqlite3.connect(destino + ".part")

            try:
                (origem or self.banco.conn).backup(copia)
            finally:
                copia.close()

            os.replace(destino + ".part", destino)
        except (sqlite3.Error, OSError) as erro:
            if destino:
                try:
                    os.remove(destino + ".part")
                except OSError:
                    pass

            raise ErroBackup(
                "Não foi possível criar o backup: " + _mensagem_os(erro)
            ) from erro

        return destino

    def listar(self):
        """[(caminho, data, tamanho)] do mais novo ao mais antigo."""
        if not os.path.isdir(self.pasta):
            return []

        itens = []

        for nome in os.listdir(self.pasta):
            if nome.endswith(".db"):
                caminho = os.path.join(self.pasta, nome)

                try:
                    info = os.stat(caminho)
                except OSError:
                    continue

                itens.append((caminho, info.st_mtime, info.st_size))

        return sorted(itens, key=lambda i: i[1], reverse=True)

    def aplicar_retencao(self, manter=None):
        """Apaga só backups automáticos além do limite; devolve quantos."""
        if manter is None:
            manter = self.retencao()

        automaticos = [
            i for i in self.listar()
            if os.path.basename(i[0]).startswith(self.PREFIXO_AUTO)
        ]
        removidos = 0

        for caminho, _, _ in automaticos[max(manter, 1):]:
            try:
                os.remove(caminho)
                removidos += 1
            except OSError:
                pass

        return removidos

    def retencao(self):
        try:
            return max(1, int(self.banco.obter_preferencia(
                PREF_BACKUP_RETENCAO, BACKUP_RETENCAO_PADRAO)))
        except (TypeError, ValueError):
            return BACKUP_RETENCAO_PADRAO

    def intervalo_horas(self):
        try:
            return max(0, int(self.banco.obter_preferencia(
                PREF_BACKUP_INTERVALO, BACKUP_INTERVALO_HORAS_PADRAO)))
        except (TypeError, ValueError):
            return BACKUP_INTERVALO_HORAS_PADRAO

    def backup_automatico_devido(self, agora=None):
        horas = self.intervalo_horas()

        if horas <= 0:
            return False

        agora = agora if agora is not None else time.time()

        try:
            ultimo = float(self.banco.obter_preferencia(
                PREF_BACKUP_ULTIMO_AUTO, 0))
        except (TypeError, ValueError):
            ultimo = 0

        return agora - ultimo >= horas * 3600

    def backup_automatico(self, forcar=False):
        """Backup periódico + retenção. None se não era hora; não levanta."""
        total = self.banco.conn.execute(
            "SELECT COUNT(*) FROM itens").fetchone()[0]

        if not total or not (forcar or self.backup_automatico_devido()):
            return None

        try:
            caminho = self.criar_backup("auto")
            caminho_final = os.path.join(
                self.pasta, self.PREFIXO_AUTO + os.path.basename(caminho))
            os.replace(caminho, _nome_unico(caminho_final))
        except (ErroBackup, OSError):
            return None

        self.banco.definir_preferencia(PREF_BACKUP_ULTIMO_AUTO, str(time.time()))
        self.aplicar_retencao()
        return caminho_final

    def backup_automatico_isolado(self):
        """
        Para rodar numa THREAD: usa a própria conexão (a do app só pode ser
        usada na thread principal). Devolve o caminho ou None; não levanta.
        """
        if self.banco.db_path in (":memory:", ""):
            return None

        try:
            conexao = sqlite3.connect(self.banco.db_path)
        except sqlite3.Error:
            return None

        try:
            total = conexao.execute("SELECT COUNT(*) FROM itens").fetchone()[0]

            if not total:
                return None

            caminho = self.criar_backup("auto", origem=conexao)
            final = _nome_unico(os.path.join(
                self.pasta, self.PREFIXO_AUTO + os.path.basename(caminho)))
            os.replace(caminho, final)
            return final
        except (ErroBackup, sqlite3.Error, OSError):
            return None
        finally:
            conexao.close()

    def registrar_backup_automatico(self):
        """Na thread principal, depois do backup: marca a hora e aplica a retenção."""
        self.banco.definir_preferencia(PREF_BACKUP_ULTIMO_AUTO, str(time.time()))
        self.aplicar_retencao()

    def restaurar_db(self, caminho):
        """Restaura de um arquivo .db (ex.: da pasta de backups). Tudo-ou-nada."""
        import tempfile

        tmp = tempfile.mkdtemp(prefix="nda-rest-")

        try:
            temp_db = os.path.join(tmp, "banco.db")
            origem = sqlite3.connect(f"file:{caminho}?mode=ro", uri=True)
            destino = sqlite3.connect(temp_db)

            try:
                origem.backup(destino)
            finally:
                origem.close()
                destino.close()

            teste = sqlite3.connect(temp_db)

            try:
                ok = teste.execute("PRAGMA integrity_check").fetchone()[0]
                tem = teste.execute(
                    "SELECT 1 FROM sqlite_master WHERE name='itens'").fetchone()
                versao = teste.execute("PRAGMA user_version").fetchone()[0]
            finally:
                teste.close()

            if ok != "ok" or not tem:
                raise ErroBackup("O arquivo de backup é inválido.")

            if versao > SCHEMA_VERSAO:
                raise ErroBackup("O backup é de uma versão mais nova do app.")

            migrado = BancoCatalogo(temp_db)
            seguranca = self.criar_backup("antes-de-restaurar")

            try:
                restaurados = migrado.conn.execute(
                    "SELECT COUNT(*) FROM itens").fetchone()[0]
                migrado.conn.backup(self.banco.conn)
                self.banco.conn.commit()
            finally:
                migrado.fechar()
        except ErroBackup:
            raise
        except (sqlite3.Error, OSError) as erro:
            raise ErroBackup(
                "Falha ao restaurar; o catálogo atual foi mantido: "
                + _mensagem_os(erro)) from erro
        finally:
            shutil.rmtree(tmp, ignore_errors=True)

        self.banco._cache_todos = None
        self.banco._cache_meta = None
        return seguranca, restaurados

    # ----- pacote ZIP -----

    def _capas_do_catalogo(self):
        """{caminho_original: nome_no_zip} das capas que existem."""
        capas = {}

        for (capa,) in self.banco.conn.execute(
            "SELECT capa FROM itens WHERE capa IS NOT NULL AND capa != ''"
        ):
            if capa not in capas and os.path.isfile(capa):
                capas[capa] = f"capas/{len(capas) + 1:05d}" + (
                    os.path.splitext(capa)[1].lower() or ".img")

        return capas

    def exportar_zip(self, destino, ao_progresso=None):
        """Gera o pacote .zip. Não inclui os arquivos de mídia."""
        import tempfile
        import zipfile

        tmp = tempfile.mkdtemp(prefix="nda-exp-")
        parcial = destino + ".part"

        try:
            copia_db = os.path.join(tmp, "banco.db")
            copia = sqlite3.connect(copia_db)

            try:
                self.banco.conn.backup(copia)
            finally:
                copia.close()

            capas = self._capas_do_catalogo()
            total = self.banco.conn.execute(
                "SELECT COUNT(*) FROM itens").fetchone()[0]
            manifesto = {
                "formato": FORMATO_BACKUP,
                "versao_formato": VERSAO_FORMATO_BACKUP,
                "schema": SCHEMA_VERSAO,
                "criado_em": datetime.now().isoformat(timespec="seconds"),
                "itens": total,
                "capas": [
                    {"arquivo": nome, "original": original}
                    for original, nome in capas.items()
                ],
                "observacao": "Contém o banco e as capas; NÃO contém os "
                              "arquivos de mídia.",
            }

            with zipfile.ZipFile(parcial, "w", zipfile.ZIP_DEFLATED) as pacote:
                pacote.write(copia_db, "banco.db")

                for i, (original, nome) in enumerate(capas.items(), 1):
                    pacote.write(original, nome)

                    if ao_progresso:
                        ao_progresso(i, len(capas))

                pacote.writestr(
                    "manifesto.json",
                    json.dumps(manifesto, ensure_ascii=False, indent=2),
                )

            os.replace(parcial, destino)
        except (sqlite3.Error, OSError, zipfile.BadZipFile) as erro:
            try:
                os.remove(parcial)
            except OSError:
                pass

            raise ErroBackup(
                "Não foi possível exportar: " + _mensagem_os(erro)
            ) from erro
        finally:
            shutil.rmtree(tmp, ignore_errors=True)

        return destino

    @staticmethod
    def validar_zip(caminho):
        """Confere o pacote sem alterar nada. Devolve o manifesto."""
        import zipfile

        try:
            with zipfile.ZipFile(caminho) as pacote:
                if pacote.testzip() is not None:
                    raise ErroBackup("O arquivo ZIP está corrompido.")

                nomes = set(pacote.namelist())

                if "manifesto.json" not in nomes or "banco.db" not in nomes:
                    raise ErroBackup(
                        "Este ZIP não é um backup do Netflix de Arquivos "
                        "(faltam manifesto.json ou banco.db)."
                    )

                try:
                    manifesto = json.loads(
                        pacote.read("manifesto.json").decode("utf-8"))
                except (ValueError, UnicodeDecodeError) as erro:
                    raise ErroBackup("Manifesto ilegível.") from erro

                if (
                    not isinstance(manifesto, dict)
                    or manifesto.get("formato") != FORMATO_BACKUP
                ):
                    raise ErroBackup("Formato de backup desconhecido.")

                versao = manifesto.get("versao_formato")

                if not isinstance(versao, int) or versao > VERSAO_FORMATO_BACKUP:
                    raise ErroBackup(
                        "Backup de uma versão mais nova do aplicativo "
                        f"(formato {versao}). Atualize o programa."
                    )

                schema = manifesto.get("schema")

                if not isinstance(schema, int) or schema > SCHEMA_VERSAO:
                    raise ErroBackup(
                        "O banco do backup é mais novo que esta versão."
                    )

                for capa in manifesto.get("capas", []):
                    nome = capa.get("arquivo", "") if isinstance(capa, dict) else ""

                    if nome not in nomes or nome.startswith(("/", "..")) \
                            or ".." in nome.split("/"):
                        raise ErroBackup(
                            f"Capa ausente ou inválida no pacote: {nome!r}")

                return manifesto
        except zipfile.BadZipFile as erro:
            raise ErroBackup("O arquivo não é um ZIP válido.") from erro
        except OSError as erro:
            raise ErroBackup(
                "Não foi possível ler o arquivo: " + _mensagem_os(erro)
            ) from erro

    def restaurar_zip(self, caminho):
        """
        Valida, faz um backup de segurança do catálogo atual e só então
        substitui os dados. Tudo é preparado numa pasta temporária; se algo
        falhar antes da troca, nada do catálogo atual muda. Devolve
        (backup_de_seguranca, itens_restaurados).
        """
        import tempfile
        import zipfile

        manifesto = self.validar_zip(caminho)
        tmp = tempfile.mkdtemp(prefix="nda-rest-")
        capas_novas = []

        try:
            with zipfile.ZipFile(caminho) as pacote:
                temp_db = os.path.join(tmp, "banco.db")

                with pacote.open("banco.db") as origem, open(temp_db, "wb") as saida:
                    shutil.copyfileobj(origem, saida)

                try:
                    teste = sqlite3.connect(temp_db)
                    ok = teste.execute("PRAGMA integrity_check").fetchone()[0]
                    tem_itens = teste.execute(
                        "SELECT name FROM sqlite_master "
                        "WHERE type='table' AND name='itens'").fetchone()
                    teste.close()
                except sqlite3.DatabaseError as erro:
                    raise ErroBackup("O banco do backup está corrompido.") from erro

                if ok != "ok" or not tem_itens:
                    raise ErroBackup("O banco do backup é inválido.")

                # Migra o banco restaurado numa cópia (backup antigo -> atual).
                migrado = BancoCatalogo(temp_db)
                mapa = {}
                os.makedirs(self.pasta_capas, exist_ok=True)

                for capa in manifesto.get("capas", []):
                    destino = _nome_unico(os.path.join(
                        self.pasta_capas,
                        "restaurada-" + os.path.basename(capa["arquivo"])))
                    with pacote.open(capa["arquivo"]) as origem, \
                            open(destino, "wb") as saida:
                        shutil.copyfileobj(origem, saida)

                    capas_novas.append(destino)
                    mapa[capa["original"]] = destino

                for item_id, capa in migrado.conn.execute(
                    "SELECT id, capa FROM itens WHERE capa IS NOT NULL "
                    "AND capa != ''"
                ).fetchall():
                    migrado.conn.execute(
                        "UPDATE itens SET capa=? WHERE id=?",
                        (mapa.get(capa, capa if os.path.isfile(capa) else None),
                         item_id))

                migrado.conn.commit()
                restaurados = migrado.conn.execute(
                    "SELECT COUNT(*) FROM itens").fetchone()[0]

                seguranca = self.criar_backup("antes-de-restaurar")

                try:
                    migrado.conn.backup(self.banco.conn)
                    self.banco.conn.commit()
                finally:
                    migrado.fechar()
        except ErroBackup:
            self._limpar(capas_novas)
            raise
        except (sqlite3.Error, OSError, zipfile.BadZipFile) as erro:
            self._limpar(capas_novas)
            raise ErroBackup(
                "Falha ao restaurar; o catálogo atual foi mantido: "
                + _mensagem_os(erro)
            ) from erro
        finally:
            shutil.rmtree(tmp, ignore_errors=True)

        self.banco._cache_todos = None
        self.banco._cache_meta = None
        return seguranca, restaurados

    @staticmethod
    def _limpar(caminhos):
        for caminho in caminhos:
            try:
                os.remove(caminho)
            except OSError:
                pass


# ---------- Importação: ordem natural, episódios e varredura ----------

def chave_natural(texto):
    """
    Chave de ordenação natural: "Episódio 2" vem antes de "Episódio 10".
    Sem acentos e sem diferenciar caixa; números comparados como números.
    """
    partes = re.split(r"(\d+)", normalizar_texto(texto))
    return [int(p) if p.isdigit() else p for p in partes], texto


def categoria_do_arquivo(nome):
    ext = os.path.splitext(nome)[1].lower()

    for categoria, extensoes in CATEGORIAS_ARQUIVO.items():
        if ext in extensoes:
            return categoria

    return CATEGORIA_OUTROS


def limpar_rotulo_arquivo(texto):
    """Rótulos/grupos não podem conter os separadores internos do banco."""
    texto = (texto or "").replace(SEPARADOR_ARQ, " ").replace("\r", " ")
    texto = texto.replace(SEPARADOR_LISTA, " ").replace(MARCADOR_GRUPO, "")
    return " ".join(texto.split())


_PADROES_TEMPORADA_EPISODIO = (
    re.compile(r"[sS](\d{1,3})[\s._-]*[eE](\d{1,4})(?!\d)"),
    re.compile(r"(?<![\dA-Za-z])(\d{1,2})[xX](\d{1,4})(?![\dA-Za-z])"),
    re.compile(
        r"(?i)temp(?:orada)?\.?\s*(\d{1,3})\D{0,4}ep(?:is[oó]dio)?\.?\s*(\d{1,4})"
    ),
    re.compile(r"(?i)season\s*(\d{1,3})\D{0,4}episode\s*(\d{1,4})"),
)
_PADROES_SO_EPISODIO = (
    re.compile(r"(?i)(?<![a-z])ep(?:is[oó]dio|isode)?\.?\s*#?(\d{1,4})(?!\d)"),
    re.compile(r"(?i)(?<![a-z0-9])e(\d{2,4})(?![a-z0-9])"),
    re.compile(r"^\s*(\d{1,3})(?!\d)\s*[-._)]"),
    # «Nome do anime - 96 [grupo][720p]»: número depois de um hífen.
    re.compile(r"(?:^|[\s._])[-–]\s*(\d{1,3})(?!\d)(?=[\s._\[(]|$)"),
)
_PADROES_TEMPORADA_PASTA = (
    re.compile(
        r"(?i)^\s*(?:temporada|temp\.?|season|saison|stagione)\s*[-_ ]*(\d{1,3})\b"
    ),
    re.compile(r"(?i)^\s*s(\d{1,3})\s*$"),
    re.compile(r"(?i)^\s*t(\d{1,3})\s*$"),
    re.compile(r"(?i)\b(\d{1,3})\s*(?:ª|a)?\s*temporada\b"),
)
_RUIDO_NOME = re.compile(
    r"(?i)[\s._\-\[(]*(\d{3,4}p|x26[45]|h\.?26[45]|hevc|web[-.\s]?dl|webrip|"
    r"blu-?ray|brrip|hdtv|dvdrip|aac\d?|ac3|dts|10bit|multi|dual|"
    r"legendado|dublado)(?![a-z]).*$"
)


def detectar_episodio(nome):
    """
    Sugere (temporada, episódio, trecho) a partir do nome do arquivo:
    S01E01, 1x02, "Temporada 1 Episódio 3", "Episódio 03", "E03", "03 - ...".
    É uma SUGESTÃO: pode errar, e o usuário corrige na prévia.
    """
    stem = os.path.splitext(nome or "")[0]

    for padrao in _PADROES_TEMPORADA_EPISODIO:
        achado = padrao.search(stem)

        if achado:
            return int(achado.group(1)), int(achado.group(2)), achado.span()

    for padrao in _PADROES_SO_EPISODIO:
        achado = padrao.search(stem)

        if achado:
            return None, int(achado.group(1)), achado.span()

    return None, None, None


def detectar_temporada_pasta(nome_pasta):
    """Número da temporada de uma pasta ("Temporada 2", "S02", "T2"...)."""
    for padrao in _PADROES_TEMPORADA_PASTA:
        achado = padrao.search(nome_pasta or "")

        if achado:
            return int(achado.group(1))

    return None


def rotulo_sugerido(nome, incluir_temporada=True):
    """Rótulo editável para um arquivo (episódio, se for detectado)."""
    stem = os.path.splitext(nome or "")[0]
    temporada, episodio, trecho = detectar_episodio(nome)

    if episodio is None:
        return limpar_rotulo_arquivo(stem.replace("_", " ")) or nome

    resto = stem[trecho[1]:]

    if " " not in resto.strip():
        resto = resto.replace(".", " ").replace("_", " ")

    resto = _RUIDO_NOME.sub("", resto)
    resto = re.sub(r"^[\s._\-–—:]+|[\s._\-–—:]+$", "", resto)
    resto = limpar_rotulo_arquivo(resto)

    if temporada is not None and incluir_temporada:
        base = f"S{temporada:02d}E{episodio:02d}"
    else:
        base = f"Episódio {episodio:02d}"

    return f"{base} - {resto}" if resto else base


def varrer_pasta(
    raiz, recursivo=True, cancelamento=None, ao_progresso=None,
    profundidade_max=20
):
    """
    Lista os arquivos de uma pasta SEM tocar neles (só leitura). Pode rodar
    numa thread: não usa Tk nem SQLite. Não segue links para pastas.

    Devolve {"arquivos": [...], "avisos": [...], "cancelado": bool}, onde
    cada arquivo é um dict (caminho, rel, pasta_rel, nome, categoria,
    tamanho, erro). Falhas em uma pasta ou arquivo viram avisos/erro da
    entrada e não interrompem o resto.
    """
    resultado = {"arquivos": [], "avisos": [], "cancelado": False}
    raiz = os.path.abspath(raiz)
    pilha = [(raiz, "", 0)]
    contador = 0

    def cancelado():
        return cancelamento is not None and cancelamento.is_set()

    while pilha:
        if cancelado():
            resultado["cancelado"] = True
            break

        pasta, rel_pasta, nivel = pilha.pop()

        try:
            with os.scandir(pasta) as entradas:
                itens = list(entradas)
        except OSError as erro:
            resultado["avisos"].append(
                f"Pasta inacessível: {pasta} ({erro.strerror or erro})"
            )
            continue

        for entrada in sorted(itens, key=lambda e: chave_natural(e.name)):
            if cancelado():
                resultado["cancelado"] = True
                break

            nome = entrada.name

            try:
                eh_pasta = entrada.is_dir(follow_symlinks=False)
            except OSError:
                eh_pasta = False

            if eh_pasta:
                if (
                    recursivo
                    and nivel < profundidade_max
                    and not nome.startswith(".")
                    and nome.casefold() not in PASTAS_DE_SISTEMA
                ):
                    sub = f"{rel_pasta}/{nome}" if rel_pasta else nome
                    pilha.append((entrada.path, sub, nivel + 1))

                continue

            if nome.startswith(".") or nome.casefold() in ARQUIVOS_IGNORADOS:
                continue

            erro_arquivo = None
            tamanho = 0

            try:
                if not entrada.is_file():
                    erro_arquivo = "Link quebrado ou item especial"
                else:
                    tamanho = entrada.stat().st_size
            except OSError as erro:
                erro_arquivo = erro.strerror or str(erro)

            if SEPARADOR_LISTA in entrada.path or "\r" in entrada.path:
                erro_arquivo = "O caminho contém uma quebra de linha"

            contador += 1
            resultado["arquivos"].append({
                "caminho": os.path.abspath(entrada.path),
                "rel": f"{rel_pasta}/{nome}" if rel_pasta else nome,
                "pasta_rel": rel_pasta,
                "nome": nome,
                "categoria": categoria_do_arquivo(nome),
                "tamanho": tamanho,
                "erro": erro_arquivo,
            })

            if ao_progresso is not None and contador % 100 == 0:
                ao_progresso(contador, pasta)

    if ao_progresso is not None:
        ao_progresso(contador, raiz)

    return resultado


def filtrar_arquivos(arquivos, categorias, extensoes_extras=()):
    """Mantém as categorias marcadas e as extensões extras ('.xyz')."""
    extras = {
        e.strip().lower() if e.strip().startswith(".")
        else "." + e.strip().lower()
        for e in extensoes_extras if e.strip()
    }
    categorias = set(categorias)

    return [
        a for a in arquivos
        if a["categoria"] in categorias
        or os.path.splitext(a["nome"])[1].lower() in extras
    ]


def nome_grupo_da_pasta(pasta_rel):
    """Nome sugerido do grupo para uma subpasta ('' = a raiz)."""
    if not pasta_rel:
        return None

    partes = pasta_rel.split("/")
    temporada = detectar_temporada_pasta(partes[-1])
    ultimo = f"Temporada {temporada}" if temporada is not None else partes[-1]
    return limpar_rotulo_arquivo(" / ".join(partes[:-1] + [ultimo]))


def _temporada_do_arquivo(arquivo):
    temporada, _, _ = detectar_episodio(arquivo["nome"])

    if temporada is not None:
        return temporada

    for parte in reversed((arquivo["pasta_rel"] or "").split("/")):
        temporada = detectar_temporada_pasta(parte)

        if temporada is not None:
            return temporada

    return None


MIN_VIDEOS_ROTULO_EPISODIO = 3     # a partir daqui o grupo vira «Episódio N»


def rotulos_de_episodio(arquivos, grupo):
    """
    {caminho: rótulo} para os vídeos de um grupo com vários vídeos.

    Rótulo = «Episódio N» para arquivos soltos (sem subpasta) e
    «<subpasta>: Episódio N» dentro de uma subpasta. N é o número
    detectado no nome quando ele existe e é único em todo o grupo; senão
    é a posição na ordem natural (1, 2, 3...). Grupos com poucos vídeos
    mantêm o rótulo sugerido a partir do nome do arquivo.
    """
    videos = [a for a in arquivos if a["categoria"] == "Vídeos"]

    if len(videos) < MIN_VIDEOS_ROTULO_EPISODIO:
        return {}

    detectados = [detectar_episodio(a["nome"])[1] for a in videos]
    usar_detectados = (
        None not in detectados and len(set(detectados)) == len(detectados))
    prefixo = f"{grupo}: " if grupo else ""

    return {
        a["caminho"]: f"{prefixo}Episódio "
        f"{detectados[i] if usar_detectados else i + 1}"
        for i, a in enumerate(videos)
    }


def montar_linhas_importacao(
    arquivos, modo=MODO_AGRUPAR_AUTO, caminhos_cadastrados=None
):
    """
    Transforma os arquivos encontrados em linhas editáveis da prévia, já com
    grupo, rótulo sugerido e estado (novo / duplicado / erro).

    Devolve (linhas, ordem_dos_grupos, modo_usado). `caminhos_cadastrados`
    é {chave_normalizada: (item_id, nome)} (BancoCatalogo.mapa_caminhos).
    """
    caminhos_cadastrados = caminhos_cadastrados or {}

    if modo == MODO_AGRUPAR_AUTO:
        if any(a["pasta_rel"] for a in arquivos):
            modo = MODO_AGRUPAR_SUBPASTAS
        elif len({
            t for t in (_temporada_do_arquivo(a) for a in arquivos)
            if t is not None
        }) >= 2:
            modo = MODO_AGRUPAR_TEMPORADAS
        else:
            modo = MODO_AGRUPAR_UNICO

    grupos = {}

    for arquivo in arquivos:
        if modo == MODO_AGRUPAR_SUBPASTAS:
            grupo = nome_grupo_da_pasta(arquivo["pasta_rel"])
        elif modo == MODO_AGRUPAR_TEMPORADAS:
            temporada = _temporada_do_arquivo(arquivo)
            grupo = f"Temporada {temporada}" if temporada is not None else None
        else:
            grupo = None

        grupos.setdefault(grupo, []).append(arquivo)

    com_temporada = modo in (MODO_AGRUPAR_SUBPASTAS, MODO_AGRUPAR_TEMPORADAS)

    def chave_grupo(nome):
        return (nome is None, chave_natural(nome or ""))

    linhas = []
    ordem = sorted(grupos, key=chave_grupo)

    for grupo in ordem:
        ordenados = sorted(
            grupos[grupo], key=lambda a: chave_natural(a["nome"]))
        rotulos_ep = rotulos_de_episodio(ordenados, grupo)

        for arquivo in ordenados:
            estado = "novo"
            detalhe = ""

            if arquivo["erro"]:
                estado, detalhe = "erro", arquivo["erro"]
            else:
                try:
                    chave = normalizar_caminho_local(arquivo["caminho"])
                except (OSError, ValueError, RuntimeError) as erro:
                    estado, detalhe = "erro", str(erro)
                else:
                    if chave in caminhos_cadastrados:
                        estado = "duplicado"
                        detalhe = f"já cadastrado em «{caminhos_cadastrados[chave][1]}»"

            linhas.append({
                "selecionado": estado == "novo",
                "grupo": grupo,
                "rotulo": rotulos_ep.get(arquivo["caminho"]) or rotulo_sugerido(
                    arquivo["nome"],
                    incluir_temporada=not (
                        com_temporada and grupo is not None
                    ),
                ),
                "caminho": arquivo["caminho"],
                "rel": arquivo["rel"],
                "tamanho": arquivo["tamanho"],
                "categoria": arquivo["categoria"],
                "estado": estado,
                "detalhe": detalhe,
            })

    return linhas, ordem, modo


def agrupar_linhas(linhas, ordem_grupos, somente_selecionadas=True):
    """
    Linhas editadas -> estrutura do catálogo [[grupo, [(rótulo, caminho)]]].
    Respeita a ordem dos grupos e das linhas; descarta grupos vazios.
    """
    nomes = list(ordem_grupos)

    for linha in linhas:
        if linha["grupo"] not in nomes:
            nomes.append(linha["grupo"])

    resultado = []

    for nome in nomes:
        arquivos = [
            (limpar_rotulo_arquivo(l["rotulo"]) or os.path.basename(l["caminho"]),
             l["caminho"])
            for l in linhas
            if l["grupo"] == nome
            and (l["selecionado"] or not somente_selecionadas)
            and l["estado"] != "erro"
        ]

        if arquivos:
            resultado.append([
                limpar_rotulo_arquivo(nome) if nome else None, arquivos
            ])

    # Grupo sem nome (arquivos soltos) vai por último.
    resultado.sort(key=lambda g: g[0] is None)
    return resultado


def mesclar_grupos(existentes, novos):
    """
    Junta `novos` a `existentes` (grupos de mesmo nome são unidos) sem
    repetir caminhos já presentes. Devolve (grupos, adicionados, ignorados).
    """
    resultado = [[nome, list(arquivos)] for nome, arquivos in existentes]
    presentes = set()

    for _, arquivos in resultado:
        for _, caminho in arquivos:
            try:
                presentes.add(normalizar_caminho_local(caminho))
            except (OSError, ValueError, RuntimeError):
                presentes.add(caminho)

    adicionados = 0
    ignorados = []

    for nome, arquivos in novos:
        alvo = None

        for grupo in resultado:
            if (grupo[0] is None and nome is None) or (
                grupo[0] is not None and nome is not None
                and normalizar_texto(grupo[0]) == normalizar_texto(nome)
            ):
                alvo = grupo
                break

        for rotulo, caminho in arquivos:
            try:
                chave = normalizar_caminho_local(caminho)
            except (OSError, ValueError, RuntimeError):
                chave = caminho

            if chave in presentes:
                ignorados.append((rotulo, caminho))
                continue

            if alvo is None:
                alvo = [nome, []]
                resultado.append(alvo)

            alvo[1].append((rotulo, caminho))
            presentes.add(chave)
            adicionados += 1

    # Grupo vazio sem nome (placeholder do cadastro) não deve sobrar.
    resultado = [g for g in resultado if g[1] or g[0] is not None]
    return resultado, adicionados, ignorados


def aplicar_operacao_tags(texto_atual, modo, valores):
    """
    Edição em lote de campos 'a, b, c': acrescentar (sem duplicar),
    substituir ou remover. Compara sem caixa nem acentos.
    """
    atuais = partes_tags(texto_atual)
    novos = []

    for valor in valores:
        valor = " ".join(str(valor).split()).strip(", ")

        if valor and normalizar_texto(valor) not in {
            normalizar_texto(v) for v in novos
        }:
            novos.append(valor)

    if modo == "substituir":
        resultado = novos
    elif modo == "remover":
        remover = {normalizar_texto(v) for v in novos}
        resultado = [a for a in atuais if normalizar_texto(a) not in remover]
    elif modo == "acrescentar":
        resultado = list(atuais)
        presentes = {normalizar_texto(a) for a in atuais}

        for valor in novos:
            if normalizar_texto(valor) not in presentes:
                resultado.append(valor)
                presentes.add(normalizar_texto(valor))
    else:
        raise ValueError(f"Modo desconhecido: {modo}")

    return ", ".join(resultado)


def chave_titulo(nome):
    """(título normalizado sem pontuação nem ano, ano ou None)."""
    base, ano = separar_ano(nome)
    chave = re.sub(r"[\W_]+", " ", normalizar_texto(base)).strip()
    return chave, ano



class JanelaPastasNaoCadastradas(tk.Toplevel):
    """
    Interface de busca integrada ao BancoCatalogo existente.

    A thread principal consulta o banco e atualiza os widgets.
    A thread auxiliar normaliza os caminhos e analisa o disco.
    """
    def __init__(self, master, db):
        super().__init__(master)

        self.db = db
        self._fila = queue.Queue()
        self._job = None
        self._buscando = False
        self._cancelamento = threading.Event()
        self._resultados = []
        self._avisos = []

        self.title("Localizar pastas não cadastradas")
        self.geometry(px_geo("900x540"))
        self.minsize(px(600), px(380))
        self.transient(master)

        self.protocol("WM_DELETE_WINDOW", self.fechar)
        self.bind("<Destroy>", self._ao_destruir, add="+")
        instalar_roda_local(self)

        form = ttk.Frame(self, padding=15)
        form.pack(fill="both", expand=True)

        ttk.Label(
            form,
            text="Localizar pastas não cadastradas",
            font=("Segoe UI", 12, "bold")
        ).pack(anchor="w", pady=(0, 8))

        ttk.Label(
            form,
            text=(
                "Escolha o diretório raiz. A busca examina somente "
                "as pastas imediatamente dentro dele."
            ),
            wraplength=px(800)
        ).pack(anchor="w", pady=(0, 10))

        linha_raiz = ttk.Frame(form)
        linha_raiz.pack(fill="x")

        self.var_raiz = tk.StringVar()

        self.entry_raiz = ttk.Entry(
            linha_raiz, textvariable=self.var_raiz
        )
        self.entry_raiz.pack(
            side="left", fill="x", expand=True, padx=(0, 8)
        )
        self.entry_raiz.bind("<Return>", self._iniciar_busca)

        self.btn_escolher = ttk.Button(
            linha_raiz,
            text="Escolher diretório...",
            command=self._escolher_diretorio
        )
        self.btn_escolher.pack(side="left")

        self.var_considerar_conteudo = tk.BooleanVar(value=False)

        self.check_conteudo = ttk.Checkbutton(
            form,
            text=(
                "Também considerar cadastradas as pastas que contêm "
                "arquivos ou subpastas cadastrados"
            ),
            variable=self.var_considerar_conteudo
        )
        self.check_conteudo.pack(anchor="w", pady=(10, 2))

        ttk.Label(
            form,
            text=(
                "Desmarcado: compara o caminho exato da pasta. "
                "Marcado: considera também registros em níveis inferiores. "
                "Os nomes dos grupos e as imagens de capa não são cadastros "
                "de diretórios."
            ),
            foreground="gray",
            wraplength=px(800)
        ).pack(anchor="w", pady=(0, 10))

        barra = ttk.Frame(form)
        barra.pack(fill="x", pady=(0, 8))

        self.btn_buscar = ttk.Button(
            barra,
            text="Localizar pastas não cadastradas",
            command=self._iniciar_busca
        )
        self.btn_buscar.pack(side="left")

        self.progresso = ttk.Progressbar(
            barra, mode="indeterminate", length=130
        )
        self.progresso.pack(side="left", padx=12)

        self.var_status = tk.StringVar(
            value="Selecione um diretório e clique no botão de busca."
        )
        ttk.Label(
            form,
            textvariable=self.var_status,
            wraplength=px(800)
        ).pack(anchor="w", pady=(0, 8))

        area_lista = ttk.Frame(form)
        area_lista.pack(fill="both", expand=True)
        area_lista.rowconfigure(0, weight=1)
        area_lista.columnconfigure(0, weight=1)

        self.lista = tk.Listbox(
            area_lista,
            exportselection=False,
            selectmode=tk.BROWSE,
            font=("Segoe UI", 10)
        )
        self.lista.grid(row=0, column=0, sticky="nsew")

        scroll_vertical = ttk.Scrollbar(
            area_lista, orient="vertical", command=self.lista.yview
        )
        scroll_vertical.grid(row=0, column=1, sticky="ns")

        scroll_horizontal = ttk.Scrollbar(
            area_lista, orient="horizontal", command=self.lista.xview
        )
        scroll_horizontal.grid(row=1, column=0, sticky="ew")

        self.lista.configure(
            yscrollcommand=scroll_vertical.set,
            xscrollcommand=scroll_horizontal.set
        )

        self.lista.bind("<Double-Button-1>", self._ao_duplo_clique)
        self.lista.bind("<Return>", self._abrir_selecionada)
        self.lista.bind(
            "<<ListboxSelect>>", self._atualizar_botao_abrir
        )

        rodape = ttk.Frame(form)
        rodape.pack(fill="x", pady=(10, 0))

        self.btn_abrir = ttk.Button(
            rodape,
            text="Abrir pasta selecionada",
            command=self._abrir_selecionada,
            state="disabled"
        )
        self.btn_abrir.pack(side="left")

        self.btn_avisos = ttk.Button(
            rodape,
            text="Ver avisos",
            command=self._mostrar_avisos,
            state="disabled"
        )
        self.btn_avisos.pack(side="left", padx=8)

        ttk.Button(
            rodape, text="Fechar", command=self.fechar
        ).pack(side="right")

        ttk.Label(
            form,
            text=(
                "Duplo clique em um resultado abre somente aquela pasta. "
                "A busca não modifica o banco nem os arquivos."
            ),
            foreground="gray",
            wraplength=px(800)
        ).pack(anchor="w", pady=(8, 0))

        self.entry_raiz.focus_set()

    def _escolher_diretorio(self):
        if self._buscando:
            return

        diretorio = filedialog.askdirectory(
            title="Escolha o diretório raiz da busca",
            parent=self,
            mustexist=True
        )

        if diretorio:
            self.var_raiz.set(diretorio)

    def _definir_estado_busca(self, buscando):
        self._buscando = buscando
        estado = "disabled" if buscando else "normal"

        self.entry_raiz.configure(state=estado)
        self.btn_escolher.configure(state=estado)
        self.btn_buscar.configure(state=estado)
        self.check_conteudo.configure(state=estado)

        if buscando:
            self.btn_abrir.configure(state="disabled")
            self.btn_avisos.configure(state="disabled")
            self.progresso.start(12)
        else:
            self.progresso.stop()
            self._atualizar_botao_abrir()
            self.btn_avisos.configure(
                state="normal" if self._avisos else "disabled"
            )

    def _iniciar_busca(self, event=None):
        if self._buscando:
            return "break"

        diretorio = self.var_raiz.get().strip()

        if not diretorio:
            messagebox.showwarning(
                "Diretório necessário",
                "Informe ou selecione o diretório raiz da busca.",
                parent=self
            )
            return "break"

        # SQLite permanece na thread principal.
        # Uma nova consulta é feita a cada busca para refletir alterações
        # dos cadastros, sem criar outra fonte de dados.
        try:
            caminhos = self.db.caminhos_cadastrados()
        except sqlite3.Error as erro:
            messagebox.showerror(
                "Erro ao consultar o catálogo",
                str(erro),
                parent=self
            )
            return "break"

        considerar_conteudo = self.var_considerar_conteudo.get()

        self._resultados = []
        self._avisos = []
        self.lista.delete(0, tk.END)
        self.var_status.set("Analisando o diretório...")

        self._cancelamento = threading.Event()
        cancelamento = self._cancelamento
        fila = self._fila

        self._definir_estado_busca(True)

        def tarefa():
            try:
                resultado = localizar_pastas_nao_cadastradas(
                    diretorio,
                    caminhos,
                    considerar_conteudo=considerar_conteudo,
                    cancelamento=cancelamento
                )
            except Exception as erro:
                resultado = {
                    "pastas": [],
                    "total_pastas": 0,
                    "cadastradas": 0,
                    "avisos": [],
                    "erro": f"Erro inesperado durante a busca:\n{erro}",
                    "cancelado": False
                }

            if not cancelamento.is_set():
                fila.put(resultado)

        try:
            threading.Thread(target=tarefa, daemon=True).start()
        except RuntimeError as erro:
            self._definir_estado_busca(False)
            self.var_status.set("Não foi possível iniciar a busca.")
            messagebox.showerror(
                "Erro ao iniciar busca", str(erro), parent=self
            )
            return "break"

        self._job = self.after(100, self._verificar_resultado)
        return "break"

    def _verificar_resultado(self):
        self._job = None

        if not widget_existe(self):
            return

        try:
            resultado = self._fila.get_nowait()
        except queue.Empty:
            self._job = self.after(100, self._verificar_resultado)
            return

        self._avisos = resultado["avisos"]
        self._definir_estado_busca(False)

        if resultado["cancelado"]:
            self.var_status.set("Busca cancelada.")
            return

        if resultado["erro"]:
            # Não mostra resultados parciais como se a busca fosse completa.
            self.var_status.set(
                "A busca não foi concluída. Confira o diretório e o acesso."
            )
            messagebox.showerror(
                "Erro ao localizar pastas",
                resultado["erro"],
                parent=self
            )
            return

        self._resultados = resultado["pastas"]

        if self._resultados:
            self.lista.insert(tk.END, *self._resultados)

        texto = (
            f"{resultado['total_pastas']} pasta(s) imediata(s) verificada(s); "
            f"{resultado['cadastradas']} já cadastrada(s); "
            f"{len(self._resultados)} não cadastrada(s)."
        )

        if self._avisos:
            texto += (
                f" Atenção: {len(self._avisos)} ocorrência(s) "
                "não puderam ser verificadas. Clique em 'Ver avisos'."
            )
        elif not self._resultados:
            texto += " Nenhuma pasta não cadastrada foi encontrada."

        self.var_status.set(texto)
        self._atualizar_botao_abrir()

    def _atualizar_botao_abrir(self, event=None):
        habilitado = (
            not self._buscando
            and bool(self.lista.curselection())
        )
        self.btn_abrir.configure(
            state="normal" if habilitado else "disabled"
        )

    def _ao_duplo_clique(self, event):
        if self._buscando or not self._resultados:
            return "break"

        indice = self.lista.nearest(event.y)
        bbox = self.lista.bbox(indice)

        # Evita abrir o último item ao clicar na área vazia da lista.
        if bbox is None:
            return "break"

        _, y, _, altura = bbox

        if not y <= event.y < y + altura:
            return "break"

        self.lista.selection_clear(0, tk.END)
        self.lista.selection_set(indice)
        self._abrir_selecionada()
        return "break"

    def _abrir_selecionada(self, event=None):
        if self._buscando:
            return "break"

        selecao = self.lista.curselection()

        if not selecao:
            return "break"

        indice = selecao[0]

        if not 0 <= indice < len(self._resultados):
            return "break"

        caminho = self._resultados[indice]

        try:
            if not stat.S_ISDIR(Path(caminho).stat().st_mode):
                raise NotADirectoryError(
                    "O caminho selecionado não é mais uma pasta."
                )
        except (OSError, ValueError) as erro:
            messagebox.showerror(
                "Pasta indisponível",
                f"Não foi possível acessar a pasta:\n{caminho}\n\n{erro}",
                parent=self
            )
            return "break"

        # Reutiliza a abertura multiplataforma já existente.
        # No Windows essa função utiliza os.startfile().
        abrir_caminho(caminho)
        return "break"

    def _mostrar_avisos(self):
        if not self._avisos:
            return

        janela = tk.Toplevel(self)
        janela.title("Avisos da busca")
        janela.geometry(px_geo("750x420"))
        janela.transient(self)

        ttk.Label(
            janela,
            text=(
                "Estas ocorrências não puderam ser verificadas. "
                "Os resultados podem não incluir todas as pastas."
            ),
            wraplength=px(700)
        ).pack(anchor="w", padx=12, pady=12)

        area = ttk.Frame(janela)
        area.pack(fill="both", expand=True, padx=12, pady=(0, 12))

        texto = tk.Text(area, wrap="word")
        texto.pack(side="left", fill="both", expand=True)

        scrollbar = ttk.Scrollbar(
            area, orient="vertical", command=texto.yview
        )
        scrollbar.pack(side="right", fill="y")
        texto.configure(yscrollcommand=scrollbar.set)

        texto.insert("1.0", "\n\n".join(self._avisos))
        texto.configure(state="disabled")

    def _ao_destruir(self, event):
        if event.widget is self:
            self._cancelamento.set()
            cancelar_job(self, self._job)
            self._job = None

    def fechar(self):
        self._cancelamento.set()
        cancelar_job(self, self._job)
        self._job = None
        self.progresso.stop()
        self.destroy()


# ---------- Imagens ----------

# ---------- Tema escuro compartilhado pelas janelas novas ----------

def aplicar_tema_base(widget):
    """
    Tema ttk «clam» (idempotente). No Windows o tema nativo («vista»)
    ignora cores de fundo e de texto configuradas nos estilos: botões e
    campos ficavam claros com letras brancas, ilegíveis. O clam respeita as
    cores definidas e é igual em todos os sistemas.
    """
    estilo = ttk.Style(widget)

    if estilo.theme_use() != "clam" and "clam" in estilo.theme_names():
        estilo.theme_use("clam")

    return estilo


def configurar_tema_escuro(widget):
    """Estilos ttk 'Escuro.*' (idempotente), no padrão visual do app."""
    estilo = aplicar_tema_base(widget)
    base = "#1c1c1c"
    estilo.configure("Escuro.TFrame", background=FUNDO_CARD)
    estilo.configure("Escuro.TLabel", background=FUNDO_CARD, foreground="white")
    estilo.configure(
        "EscuroCinza.TLabel", background=FUNDO_CARD, foreground=COR_APAGADA
    )
    estilo.configure(
        "EscuroTitulo.TLabel", background=FUNDO_CARD, foreground="white",
        font=("Segoe UI", 13, "bold")
    )
    estilo.configure(
        "Escuro.TButton", background="#333333", foreground="white",
        borderwidth=0, padding=(10, 5), focuscolor="#333333",
        bordercolor="#333333", lightcolor="#333333", darkcolor="#333333"
    )
    estilo.map(
        "Escuro.TButton",
        background=[("active", "#4a4a4a"), ("disabled", "#2a2a2a")],
        foreground=[("disabled", "#9a9a9a")],
        lightcolor=[("active", "#4a4a4a")], darkcolor=[("active", "#4a4a4a")],
        bordercolor=[("active", "#4a4a4a")]
    )
    estilo.configure(
        "Destaque.TButton", background=COR_DESTAQUE, foreground="white",
        borderwidth=0, padding=(12, 6), font=("Segoe UI", 10, "bold"),
        focuscolor=COR_DESTAQUE, bordercolor=COR_DESTAQUE,
        lightcolor=COR_DESTAQUE, darkcolor=COR_DESTAQUE
    )
    estilo.map(
        "Destaque.TButton",
        background=[("active", COR_BOTAO_NORMAL_ATIVO),
                    ("disabled", "#5a2a2d")],
        foreground=[("disabled", "#d0b0b0")],
        lightcolor=[("active", COR_BOTAO_NORMAL_ATIVO)],
        darkcolor=[("active", COR_BOTAO_NORMAL_ATIVO)],
        bordercolor=[("active", COR_BOTAO_NORMAL_ATIVO)]
    )

    for tipo in ("TCheckbutton", "TRadiobutton"):
        estilo.configure(
            f"Escuro.{tipo}", background=FUNDO_CARD, foreground="white"
        )
        estilo.map(
            f"Escuro.{tipo}", background=[("active", FUNDO_CARD)],
            foreground=[("disabled", "#777777")]
        )

    estilo.configure(
        "Escuro.TEntry", fieldbackground=base, foreground="white",
        insertcolor="white", bordercolor="#555555", lightcolor="#555555",
        darkcolor="#555555", selectbackground="#5a1015",
        selectforeground="white"
    )
    estilo.map(
        "Escuro.TEntry", fieldbackground=[("disabled", "#2a2a2a")],
        foreground=[("disabled", "#9a9a9a")]
    )
    estilo.configure(
        "Escuro.TCombobox", fieldbackground=base, background="#333333",
        foreground="white", arrowcolor="white", bordercolor="#555555",
        lightcolor="#555555", darkcolor="#555555", selectbackground=base,
        selectforeground="white"
    )
    estilo.map(
        "Escuro.TCombobox",
        fieldbackground=[("readonly", base), ("disabled", "#2a2a2a")],
        foreground=[("readonly", "white"), ("disabled", "#9a9a9a")],
        selectbackground=[("readonly", base)],
        selectforeground=[("readonly", "white")]
    )
    estilo.configure(
        "Escuro.Treeview", background=base, fieldbackground=base,
        foreground="white", rowheight=px(24), borderwidth=0
    )
    estilo.map(
        "Escuro.Treeview",
        background=[("selected", "#5a1015")],
        foreground=[("selected", "white")]
    )
    estilo.configure(
        "Escuro.Treeview.Heading", background="#333333", foreground="white",
        relief="flat", bordercolor="#444444", lightcolor="#333333",
        darkcolor="#333333"
    )
    estilo.map(
        "Escuro.Treeview.Heading", background=[("active", "#4a4a4a")])
    estilo.configure(
        "Escuro.Horizontal.TProgressbar", troughcolor="#262626",
        background=COR_DESTAQUE
    )
    estilo.configure(
        "Escuro.TLabelframe", background=FUNDO_CARD, foreground="white"
    )
    estilo.configure(
        "Escuro.TLabelframe.Label", background=FUNDO_CARD, foreground="white"
    )
    widget.option_add("*TCombobox*Listbox.background", base)
    widget.option_add("*TCombobox*Listbox.foreground", "white")


def formatar_tamanho(bytes_):
    valor = float(bytes_ or 0)

    for unidade in ("B", "KB", "MB", "GB", "TB"):
        if valor < 1024 or unidade == "TB":
            return f"{valor:.0f} {unidade}" if unidade == "B" \
                else f"{valor:.1f} {unidade}"

        valor /= 1024


def pedir_texto(janela, titulo, rotulo, inicial=""):
    """Diálogo simples e escuro de uma linha; None se cancelado."""
    return simpledialog.askstring(
        titulo, rotulo, initialvalue=inicial, parent=janela
    )


# ---------- Importação de pasta ----------

# ---------- Importar biblioteca: uma pasta com várias mídias diferentes ----------

COLECAO_REVISAR = "Revisar depois"
SEGUNDOS_ESCOLHA_AUTO = 3          # tempo para trocar a opção antes de seguir
MIN_PONTOS_CONFIANCA = 2.0         # abaixo disso o item vai para «Revisar depois»
_SEPARADOR_AUTOR = re.compile(r"\s+[-–—]\s+")
_COLCHETES = re.compile(r"\[[^\]]*\]|\{[^}]*\}")


def titulo_de_nome(nome, eh_arquivo=True):
    """
    Nome de arquivo/pasta -> (título para busca, dica de autor).
    «Dom Casmurro - Machado de Assis.pdf» -> ("Dom Casmurro", "Machado de Assis")
    «Cidade.de.Deus.2002.1080p.mkv» -> ("Cidade de Deus (2002)", "")
    """
    texto = os.path.splitext(nome)[0] if eh_arquivo else nome
    texto = _COLCHETES.sub(" ", texto)

    if " " not in texto.strip():
        texto = texto.replace(".", " ").replace("_", " ")
    else:
        texto = texto.replace("_", " ")

    texto = _RUIDO_NOME.sub("", texto)
    ano = None
    achado = re.search(r"[\s(\[]((?:19|20)\d{2})[)\]]?\s*$", texto)

    if achado:
        ano = achado.group(1)
        texto = texto[:achado.start()]

    texto = re.sub(r"^\s*\d{1,3}\s*[-._)]\s+", "", texto)   # «01 - Nome»
    autor = ""
    partes = _SEPARADOR_AUTOR.split(texto.strip(), maxsplit=1)

    if (
        len(partes) == 2 and partes[0].strip() and partes[1].strip()
        and not re.fullmatch(r"[\d\s.]+", partes[1])
    ):
        texto, autor = partes[0], partes[1]

    texto = re.sub(r"\s+[-–—]\s*\d{1,4}\s*$", "", texto)
    texto = " ".join(re.sub(r"[\s._\-–—:]+$", "", texto).split())
    autor = " ".join(autor.split())

    if not texto:
        texto = " ".join((os.path.splitext(nome)[0] if eh_arquivo else nome)
                         .replace("_", " ").split())

    return (f"{texto} ({ano})" if ano else texto), autor


# «[Grupo] Nome - 012 [1080p].mkv»: jeito típico de nomear episódio de anime.
_NOME_FANSUB = re.compile(r"^\[(?!\d{4}\])[^\]]+\].*?\s-\s\d{2,4}(?:v\d)?\b")


def tipo_sugerido_para(arquivos):
    """Tipo do item pelo conteúdo: vídeos, áudios ou documentos."""
    contagem = {}

    for arquivo in arquivos:
        contagem[arquivo["categoria"]] = contagem.get(arquivo["categoria"], 0) + 1

    if not contagem:
        return ""

    principal = max(contagem, key=contagem.get)
    quantos = contagem[principal]

    if principal == "Vídeos":
        fansub = sum(1 for a in arquivos if a["categoria"] == "Vídeos"
                     and _NOME_FANSUB.search(a["nome"]))

        if fansub and fansub >= quantos / 2:
            return "Anime"

        em_temporada = any(
            detectar_temporada_pasta(parte) is not None
            for a in arquivos for parte in (a["pasta_rel"] or "").split("/")
        ) or any(detectar_episodio(a["nome"])[0] is not None for a in arquivos)

        if em_temporada:
            return "Série"

        com_episodio = sum(
            1 for a in arquivos
            if a["categoria"] == "Vídeos"
            and detectar_episodio(a["nome"])[1] is not None
        )
        return "Série" if quantos >= 2 and com_episodio >= max(2, quantos // 2) \
            else ("Série" if quantos >= MIN_VIDEOS_ROTULO_EPISODIO else "Filme")

    if principal == "Áudio":
        return "Álbum musical" if quantos >= 2 else "Música"

    if principal == "Documentos":
        exts = {os.path.splitext(a["nome"])[1].lower() for a in arquivos}
        return "História em quadrinhos" if exts & {".cbz", ".cbr"} else "Livro"

    return ""


_NOMES_DE_CATEGORIA = {
    "midias", "media", "videos", "downloads", "documentos", "outros",
    "biblioteca", "acervo", "colecao", "filmes", "series", "livros",
    "musicas", "albuns", "animes", "desenhos", "documentarios", "novelas",
    "mangas", "quadrinhos", "hqs", "jogos", "cursos", "ebooks", "audiolivros",
    "movies", "tv", "shows", "books", "music", "comics",
}


def eh_nome_de_categoria(nome):
    """«Livros», «Filmes», «Músicas»...: pasta que agrupa obras, não uma obra."""
    palavras = re.findall(r"\w+", normalizar_texto(nome))
    return bool(palavras) and all(
        p in _NOMES_DE_CATEGORIA or p in ALIAS_TIPO or p in TIPOS_CONHECIDOS
        or p in ("de", "e", "meus", "minhas", "my")
        for p in palavras
    ) and any(p not in ("de", "e", "meus", "minhas", "my") for p in palavras)


def _parece_um_item_so(arquivos):
    """
    True se os arquivos são partes de UMA obra (episódios, faixas, volumes,
    «parte 1/2»...). False se parecem obras diferentes lado a lado.
    """
    if len(arquivos) <= 1:
        return True

    # Vários áudios numa pasta quase sempre são faixas de um álbum.
    audios = sum(1 for a in arquivos if a["categoria"] == "Áudio")

    if audios >= max(2, len(arquivos) * 0.6):
        return True

    numerados = sum(
        1 for a in arquivos
        if detectar_episodio(a["nome"])[1] is not None
        or re.match(r"\s*\d{1,3}\b", a["nome"])
    )

    if numerados >= max(2, len(arquivos) // 2):
        return True

    nomes = [
        normalizar_texto(re.sub(r"\d+", " ", os.path.splitext(a["nome"])[0]))
        for a in arquivos
    ]
    prefixo = os.path.commonprefix(nomes).strip()
    menor = min(len(n) for n in nomes) or 1
    return len(prefixo) >= 0.6 * menor and len(prefixo) >= 4


def planejar_biblioteca(arquivos, raiz):
    """
    Divide os arquivos de uma pasta em itens do catálogo, sem tocar no disco.

    - cada arquivo solto na pasta escolhida vira um item;
    - cada subpasta vira um item, com os arquivos dela como episódios,
      faixas ou partes (temporadas viram grupos);
    - uma subpasta «de categoria» (Livros/, Filmes/...) com obras
      diferentes dentro é aberta: cada obra dela vira um item.

    Devolve [{"nome", "autor", "tipo", "grupos", "origem", "caminhos"}].
    """
    def arvore(lista, prefixo):
        """(arquivos diretos, {subpasta: arquivos}) relativos a `prefixo`."""
        diretos, subpastas = [], {}

        for arquivo in lista:
            rel = arquivo["pasta_rel"]
            resto = rel[len(prefixo):].lstrip("/") if prefixo else rel

            if not resto:
                diretos.append(arquivo)
            else:
                subpastas.setdefault(resto.split("/")[0], []).append(arquivo)

        return diretos, subpastas

    def relativo(lista, prefixo):
        saida = []

        for arquivo in lista:
            copia = dict(arquivo)
            rel = arquivo["pasta_rel"]
            copia["pasta_rel"] = rel[len(prefixo):].lstrip("/")
            saida.append(copia)

        return saida

    def item(nome, lista, prefixo, eh_arquivo):
        titulo, autor = titulo_de_nome(nome, eh_arquivo)
        pasta_item = prefixo if eh_arquivo else (
            f"{prefixo}/{nome}" if prefixo else nome)
        linhas, ordem, _ = montar_linhas_importacao(
            relativo(lista, pasta_item))
        grupos = agrupar_linhas(linhas, ordem)

        if not grupos:
            return None

        return {
            "nome": titulo, "autor": autor, "tipo": tipo_sugerido_para(lista),
            "grupos": grupos,
            "origem": (f"{prefixo}/" if prefixo else "") + nome,
            "caminhos": [c for _, arqs in grupos for _, c in arqs],
        }

    planos = []

    def abrir(lista, prefixo, nivel):
        diretos, subpastas = arvore(lista, prefixo)

        for arquivo in diretos:
            plano = item(arquivo["nome"], [arquivo], prefixo, True)

            if plano:
                planos.append(plano)

        for nome in sorted(subpastas, key=chave_natural):
            conteudo = subpastas[nome]
            caminho = f"{prefixo}/{nome}" if prefixo else nome
            sub_diretos, sub_pastas = arvore(conteudo, caminho)
            temporadas = [
                s for s in sub_pastas if detectar_temporada_pasta(s) is not None
            ]

            eh_categoria = nivel < 4 and not temporadas and (
                eh_nome_de_categoria(nome)
                or (sub_pastas and not sub_diretos)
                or (not sub_pastas and not _parece_um_item_so(sub_diretos))
            )

            if eh_categoria:
                abrir(conteudo, caminho, nivel + 1)
            else:
                plano = item(nome, conteudo, prefixo, False)

                if plano:
                    planos.append(plano)

    abrir(arquivos, "", 0)
    return planos


class CatalogoExistente:
    """
    Retrato do que já está no catálogo, para não cadastrar a mesma obra de
    novo. Montado na thread principal (lê o banco); as consultas podem
    rodar em qualquer thread. Três níveis, do mais ao menos certeiro:
    o mesmo caminho, o mesmo arquivo (nome + tamanho, mesmo que esteja em
    outra pasta ou outro disco) e o mesmo título (com ano e tipo).
    """

    def __init__(self, db):
        self.caminhos = {}       # caminho normalizado -> (id, nome)
        self.arquivos = []       # (nome do arquivo, caminho, id, nome do item)
        self.titulos = {}        # chave do título -> [(id, nome, ano, perfil)]
        self._assinaturas = None

        for item_id, nome, texto, tipo in db.conn.execute(
            "SELECT id, nome, arquivos, tipo FROM itens"
        ):
            chave, ano = chave_titulo(nome)
            perfil = analisar_tipo(tipo or "")[0] if tipo else None

            if chave:
                self.titulos.setdefault(chave, []).append(
                    (item_id, nome, ano, perfil))

            for _, arquivos in decodificar_grupos(texto):
                for _, caminho in arquivos:
                    try:
                        self.caminhos.setdefault(
                            normalizar_caminho_local(caminho), (item_id, nome))
                    except (OSError, ValueError, RuntimeError):
                        pass

                    self.arquivos.append(
                        (os.path.basename(caminho).casefold(), caminho,
                         item_id, nome))

    def _montar_assinaturas(self):
        """(nome, tamanho) dos arquivos cadastrados; ausentes ficam de fora."""
        self._assinaturas = {}

        for nome_arq, caminho, item_id, nome in self.arquivos:
            try:
                tamanho = os.path.getsize(caminho)
            except OSError:
                continue

            if tamanho > 0:
                self._assinaturas.setdefault(
                    (nome_arq, tamanho), (item_id, nome))

    def item_do_arquivo(self, arquivo):
        """(id, nome) do item que já tem esse arquivo, ou None."""
        try:
            chave = normalizar_caminho_local(arquivo["caminho"])
        except (OSError, ValueError, RuntimeError):
            chave = arquivo["caminho"]

        if chave in self.caminhos:
            return self.caminhos[chave]

        if not arquivo.get("tamanho"):
            return None

        if self._assinaturas is None:
            self._montar_assinaturas()

        return self._assinaturas.get(
            (arquivo["nome"].casefold(), arquivo["tamanho"]))

    def item_com_titulo(self, nome, tipo=""):
        """
        (id, nome) de um item com o mesmo título. Anos diferentes, ou tipos
        de família diferente (livro x filme), são obras diferentes.
        """
        chave, ano = chave_titulo(nome)
        perfil = analisar_tipo(tipo)[0] if tipo else None

        for item_id, existente, ano_item, perfil_item in self.titulos.get(chave, []):
            if ano and ano_item and ano != ano_item:
                continue

            if perfil and perfil_item and perfil != perfil_item:
                continue

            return item_id, existente

        return None

    def registrar(self, item_id, nome, tipo, caminhos):
        """Inclui um item recém-cadastrado (evita repetir na mesma importação)."""
        chave, ano = chave_titulo(nome)
        perfil = analisar_tipo(tipo or "")[0] if tipo else None

        if chave:
            self.titulos.setdefault(chave, []).append((item_id, nome, ano, perfil))

        for caminho in caminhos:
            try:
                self.caminhos[normalizar_caminho_local(caminho)] = (item_id, nome)
            except (OSError, ValueError, RuntimeError):
                pass


TIPOS_BIBLIOTECA = (
    # (categoria interna, rótulo, ícone, descrição, marcado por padrão)
    ("Vídeos", "Vídeos", "▶", "filmes, séries", True),
    ("Áudio", "Áudio", "♪", "músicas, álbuns", True),
    ("Documentos", "Textos", "❏", "livros, PDFs, HQs", True),
    ("Imagens", "Imagens", "▣", "fotos, artes", False),
)
_ROTULO_TIPO = {c: r.lower() for c, r, _, _, _ in TIPOS_BIBLIOTECA}
_ROTULO_TIPO_SING = {"Vídeos": "vídeo", "Áudio": "áudio",
                     "Documentos": "texto", "Imagens": "imagem"}


def separar_intrusos(arquivos):
    """
    Acha arquivos de um tipo diferente do resto da pasta onde estão (um
    vídeo salvo sem querer na pasta de um livro, a capa .jpg de um álbum).
    O tipo «da pasta» é o mais frequente; um arquivo com o nome parecido
    com o da pasta conta mais (desempata «Dom Casmurro.pdf» x «video.mp4»).
    A pasta escolhida em si (arquivos soltos) nunca é analisada.

    Devolve (normais, intrusos), com intrusos = [(arquivo, motivo)].
    """
    por_pasta = {}

    for arquivo in arquivos:
        por_pasta.setdefault(arquivo["pasta_rel"], []).append(arquivo)

    intrusos_ids = {}

    for pasta, lista in por_pasta.items():
        if not pasta:
            continue

        nome_pasta = normalizar_texto(re.sub(r"[\W_]+", " ", pasta.split("/")[-1]))
        contagem, pontos = {}, {}

        for arquivo in lista:
            cat = arquivo["categoria"]
            contagem[cat] = contagem.get(cat, 0) + 1
            stem = normalizar_texto(re.sub(
                r"[\W_]+", " ", os.path.splitext(arquivo["nome"])[0]))
            parecido = len(nome_pasta) >= 3 and (
                nome_pasta in stem or (len(stem) >= 3 and stem in nome_pasta))
            pontos[cat] = pontos.get(cat, 0) + 1 + (2 if parecido else 0)

        if len(contagem) < 2:
            continue

        sem_imagens = {c: p for c, p in pontos.items() if c != "Imagens"}
        dominante = max(sem_imagens or pontos, key=(sem_imagens or pontos).get)
        eh_temporada = detectar_temporada_pasta(pasta.split("/")[-1]) is not None
        tipo_pasta = {
            "Vídeos": "série" if eh_temporada or contagem[dominante] >= 3
            else "filme",
            "Áudio": "álbum" if contagem[dominante] >= 2 else "música",
            "Documentos": "livro",
            "Imagens": "imagens",
        }.get(dominante, dominante.lower())

        for arquivo in lista:
            cat = arquivo["categoria"]

            if cat == dominante:
                continue

            pouco = contagem[cat] <= max(1, contagem[dominante] * 0.34)

            if cat == "Imagens" or (pouco and pontos[dominante] > pontos[cat]):
                motivo = (f"{_ROTULO_TIPO_SING.get(cat, cat.lower())} numa "
                          f"pasta de {tipo_pasta}")
                intrusos_ids[id(arquivo)] = motivo

    normais = [a for a in arquivos if id(a) not in intrusos_ids]
    intrusos = [(a, intrusos_ids[id(a)]) for a in arquivos if id(a) in intrusos_ids]
    return normais, intrusos


def pontos_para_porcentagem(pontos):
    """Pontuação interna da busca -> «confiança» mostrada na tela."""
    return int(max(5, min(99, round((pontos or 0) / 7 * 100))))


def buscar_opcoes_item(plano, chaves=None, cancelamento=None):
    """
    Opções para um item planejado (pode rodar numa thread).
    Devolve (opções até 3, índice da melhor ou None). Cada opção ganha
    «porcentagem» e «miniatura» (bytes da capa reduzida, se houver).
    """
    tipo = plano.get("tipo", "")
    nome = plano["nome"]
    fontes = [FONTE_WIKIPEDIA]
    perfil, _ = analisar_tipo(tipo)

    if perfil == "livro":
        fontes.append(FONTE_OPENLIBRARY)

    if (chaves or {}).get(FONTE_TMDB) and perfil == "audiovisual":
        fontes.append(FONTE_TMDB)

    candidatos, _ = buscar_em_fontes(nome, tipo, fontes, chaves, cancelamento)
    base, ano = separar_ano(nome)
    autor = normalizar_texto(plano.get("autor", ""))

    for cand in candidatos:
        if cand.get("fonte") == FONTE_TMDB:
            cand["pontos"] = pontuar_tmdb(cand, base, tipo, ano)
        elif cand.get("fonte") != FONTE_WIKIPEDIA:
            # Outras fontes não pontuam: usa a mesma régua do título.
            cand["pontos"] = pontuar_candidato(
                dict(cand, descricao=f"{cand.get('descricao', '')} {tipo}"),
                base, tipo, ano)

        if autor and autor in normalizar_texto(cand.get("descricao", "")):
            cand["pontos"] = cand.get("pontos", 0) + 2

    candidatos.sort(key=lambda c: -c.get("pontos", 0))
    opcoes, vistos = [], set()

    for cand in candidatos:
        chave = normalizar_texto(cand.get("titulo", ""))

        if chave and chave not in vistos:
            vistos.add(chave)
            opcoes.append(cand)

        if len(opcoes) == 3:
            break

    for opcao in opcoes:
        opcao["porcentagem"] = pontos_para_porcentagem(opcao.get("pontos"))
        opcao["miniatura"] = None

        if opcao.get("capa_url") and not (
            cancelamento is not None and cancelamento.is_set()
        ):
            try:
                conteudo = _requisitar(opcao["capa_url"], 15, MAX_BYTES_CAPA)

                if _imagem_valida(conteudo):
                    opcao["miniatura"] = conteudo
            except Exception:
                pass

    melhor = 0 if opcoes and opcoes[0].get("pontos", 0) >= MIN_PONTOS_CONFIANCA \
        else None
    return opcoes, melhor


def titulo_limpo_da_opcao(opcao, nome_original):
    """«Interestelar (filme)» -> «Interestelar»; mantém o ano do arquivo."""
    titulo = re.sub(r"\s*\([^)]*\)\s*$", "", opcao.get("titulo", "")).strip()
    return titulo or nome_original


class JanelaImportarBiblioteca(tk.Toplevel):
    """
    Importa uma pasta com várias mídias diferentes: cada subpasta ou arquivo
    solto vira um item, com capa, título, gêneros etc. buscados sozinhos.

    À esquerda fica a fila; à direita, o arquivo atual e até 3 opções
    encontradas, com a melhor já escolhida. Depois de alguns segundos o app
    segue sozinho; um clique numa capa troca a escolha. O que não tiver uma
    opção confiável é cadastrado só com o nome e entra na coleção
    «Revisar depois». Em 2º plano a janela vira uma faixa compacta e não
    espera ninguém. Só LÊ o disco: nada é movido, renomeado ou apagado.
    """

    TAM_OPCAO = (150, 215)
    COR_OK = "#46be64"
    COR_ATENCAO = COR_ULTIMO_ARQUIVO
    COR_FUNDO_LISTA = "#1c1c1c"

    def __init__(self, master, db, ao_terminar, pasta_inicial=None):
        super().__init__(master)
        configurar_tema_escuro(self)
        self.configure(bg=FUNDO_CARD)
        self.db = db
        self.ao_terminar = ao_terminar
        self._fila = queue.Queue()
        self._cancelamento = threading.Event()
        self._chaves = chaves_de_api(db)
        self._planos = []
        self._idx = -1
        self._opcoes = []
        self._escolha = None
        self._dados = {}             # índice da opção -> dados detalhados
        self._buscando_dados = set()
        self._esperando_dados = False
        self._restante = 0
        self._job_contagem = None
        self._pausado = False
        self._segundo_plano = False
        self._terminado = False
        self._fotos = []
        self._colecao_revisar = None
        self._ultima_atualizacao = 0.0
        self._contagem = {"novos": 0, "revisar": 0, "pulados": 0,
                          "ja_existiam": 0, "no_catalogo": 0, "erros": 0}

        self.title("Importar biblioteca")
        self.geometry(px_geo("1000x640"))
        self.minsize(px(760), px(520))
        self.protocol("WM_DELETE_WINDOW", self._cancelar)
        self.bind("<Destroy>", self._ao_destruir, add="+")

        self._montar()
        centralizar_janela(self, master)

        pasta = pasta_inicial or filedialog.askdirectory(
            parent=self, title="Escolha a pasta da sua biblioteca")

        if not pasta:
            self.destroy()
            return

        self._raiz = os.path.abspath(pasta)
        self.lbl_status.configure(
            text=f"Analisando «{os.path.basename(self._raiz) or self._raiz}»…")
        self._catalogo = CatalogoExistente(self.db)
        threading.Thread(
            target=self._trabalho_varrer, args=(self._raiz, self._catalogo),
            daemon=True).start()
        self.after(80, self._ler_fila)

    # ----- montagem -----

    def _montar(self):
        corpo = ttk.Frame(self, padding=14, style="Escuro.TFrame")
        corpo.pack(fill="both", expand=True)
        self.corpo = corpo

        topo = ttk.Frame(corpo, style="Escuro.TFrame")
        topo.pack(fill="x")
        self.lbl_titulo = ttk.Label(
            topo, text="Importar biblioteca", style="EscuroTitulo.TLabel")
        self.lbl_titulo.pack(side="left")
        self.lbl_status = ttk.Label(
            corpo, style="EscuroCinza.TLabel", wraplength=px(900),
            text="Cada subpasta ou arquivo solto vira um item. Os arquivos "
                 "originais não são movidos, renomeados nem apagados.")
        self.lbl_status.pack(anchor="w", pady=(2, 8))

        linha_prog = ttk.Frame(corpo, style="Escuro.TFrame")
        linha_prog.pack(fill="x", pady=(0, 10))
        self.barra = tk.Canvas(
            linha_prog, height=px(10), bg="#333333", highlightthickness=0, bd=0)
        self.barra.pack(side="left", fill="x", expand=True)
        self.barra.bind("<Configure>", lambda e: self._desenhar_progresso())
        self.lbl_progresso = ttk.Label(
            linha_prog, style="EscuroCinza.TLabel", text="")
        self.lbl_progresso.pack(side="left", padx=(12, 0))

        self.meio_ancora = ttk.Frame(corpo, style="Escuro.TFrame", height=0)
        self.meio_ancora.pack(fill="x")
        self.meio = ttk.Frame(corpo, style="Escuro.TFrame")
        self.meio.pack(fill="both", expand=True)

        esquerda = tk.Frame(self.meio, bg=self.COR_FUNDO_LISTA, width=px(290))
        esquerda.pack(side="left", fill="y")
        esquerda.pack_propagate(False)
        self.lista = tk.Listbox(
            esquerda, bg=self.COR_FUNDO_LISTA, fg="white", bd=0,
            highlightthickness=0, activestyle="none",
            selectbackground="#3a1214", selectforeground="white",
            font=("Segoe UI", 10), exportselection=False)
        barra_lista = ttk.Scrollbar(esquerda, command=self.lista.yview)
        self.lista.configure(yscrollcommand=barra_lista.set)
        barra_lista.pack(side="right", fill="y")
        self.lista.pack(side="left", fill="both", expand=True,
                        padx=(8, 0), pady=8)

        direita = ttk.Frame(self.meio, style="Escuro.TFrame", padding=(18, 0, 0, 0))
        direita.pack(side="left", fill="both", expand=True)
        ttk.Label(direita, text="Arquivo", style="EscuroCinza.TLabel").pack(
            anchor="w")
        self.lbl_arquivo = tk.Label(
            direita, text="…", bg=FUNDO_CARD, fg="white", anchor="w",
            justify="left", wraplength=px(620), font=("Segoe UI", 15, "bold"))
        self.lbl_arquivo.pack(anchor="w", fill="x")
        self.lbl_opcoes = ttk.Label(
            direita, style="EscuroCinza.TLabel",
            text="Opções encontradas (a melhor já vem escolhida):")
        self.lbl_opcoes.pack(anchor="w", pady=(10, 6))

        self.area_opcoes = ttk.Frame(direita, style="Escuro.TFrame")
        self.area_opcoes.pack(anchor="w", fill="x")
        self.slots = []
        largura, altura = (px(v) for v in self.TAM_OPCAO)

        for i in range(3):
            slot = ttk.Frame(self.area_opcoes, style="Escuro.TFrame")
            slot.pack(side="left", padx=(0, px(18)), anchor="n")
            canvas = tk.Canvas(
                slot, width=largura, height=altura, bg="#222222",
                highlightthickness=px(3), highlightbackground=FUNDO_CARD,
                bd=0, cursor="hand2")
            canvas.pack()
            nome = tk.Label(
                slot, text="", bg=FUNDO_CARD, fg="white", anchor="w",
                justify="left", wraplength=largura,
                font=("Segoe UI", 10, "bold"))
            nome.pack(anchor="w", pady=(4, 0))
            legenda = tk.Label(
                slot, text="", bg=FUNDO_CARD, fg=COR_APAGADA, anchor="w",
                justify="left", wraplength=largura, font=("Segoe UI", 8))
            legenda.pack(anchor="w")

            for widget in (canvas, nome, legenda):
                widget.bind("<Button-1>", lambda e, j=i: self._escolher(j))

            self.slots.append((slot, canvas, nome, legenda))

        self.lbl_contagem = tk.Label(
            direita, text="", bg=FUNDO_CARD, fg=self.COR_ATENCAO, anchor="w",
            font=("Segoe UI", 10))
        self.lbl_contagem.pack(anchor="w", pady=(10, 0))

        rodape = ttk.Frame(corpo, style="Escuro.TFrame")
        rodape.pack(fill="x", pady=(12, 0))
        self.rodape = rodape
        self.btn_pausar = ttk.Button(
            rodape, text="Pausar", style="Escuro.TButton",
            command=self._alternar_pausa)
        self.btn_pausar.pack(side="left")
        self.btn_cancelar = ttk.Button(
            rodape, text="Cancelar", style="Escuro.TButton",
            command=self._cancelar)
        self.btn_cancelar.pack(side="left", padx=(8, 0))
        self.btn_pular = ttk.Button(
            rodape, text="Pular este", style="Escuro.TButton",
            command=self._pular)
        self.btn_pular.pack(side="left", padx=(px(40), 0))
        self.btn_revisar = ttk.Button(
            rodape, text="Revisar depois", style="Escuro.TButton",
            command=lambda: self._confirmar(revisar=True))
        self.btn_revisar.pack(side="left", padx=(8, 0))
        self.btn_fundo = ttk.Button(
            rodape, text="Rodar em 2º plano", style="Destaque.TButton",
            command=self._alternar_segundo_plano)
        self.btn_fundo.pack(side="right")
        self._habilitar_item(False)

    # ----- threads (nunca mexem no Tk: só escrevem na fila) -----

    def _trabalho_varrer(self, raiz, catalogo):
        try:
            varredura = varrer_pasta(raiz, cancelamento=self._cancelamento)
            arquivos = filtrar_arquivos(
                [a for a in varredura["arquivos"] if not a["erro"]],
                [c for c, *_ in TIPOS_BIBLIOTECA])
            novos, ja_existiam = [], 0

            for arquivo in arquivos:
                if catalogo.item_do_arquivo(arquivo):
                    ja_existiam += 1
                else:
                    novos.append(arquivo)

            normais, intrusos = separar_intrusos(novos)
            self._fila.put(("resumo", normais, intrusos, ja_existiam))
        except Exception as erro:
            self._fila.put(("falha", mensagem_de_erro(erro)))

    def _trabalho_planejar(self, arquivos, raiz, catalogo, ja_existiam):
        try:
            planos = planejar_biblioteca(arquivos, raiz)

            for plano in planos:
                plano["existente"] = catalogo.item_com_titulo(
                    plano["nome"], plano["tipo"])

            self._fila.put(("plano", planos, ja_existiam))
        except Exception as erro:
            self._fila.put(("falha", mensagem_de_erro(erro)))

    def _trabalho_opcoes(self, idx, plano):
        try:
            opcoes, melhor = buscar_opcoes_item(
                plano, self._chaves, self._cancelamento)
        except Exception as erro:
            opcoes, melhor = [], None
            self._fila.put(("aviso", mensagem_de_erro(erro)))

        self._fila.put(("opcoes", idx, opcoes, melhor))

    def _trabalho_dados(self, idx, j, opcao, tipo):
        try:
            dados = detalhar_candidato(opcao, tipo, self._chaves)
        except Exception as erro:
            dados = _dados_vazios(opcao.get("titulo", ""))
            dados["erros"].append(mensagem_de_erro(erro))

        self._fila.put(("dados", idx, j, dados))

    def _ler_fila(self):
        if not widget_existe(self):
            return

        try:
            while True:
                self._tratar(self._fila.get_nowait())
        except queue.Empty:
            pass

        self.after(80, self._ler_fila)

    def _tratar(self, msg):
        tipo = msg[0]

        if tipo == "resumo":
            self._mostrar_resumo(msg[1], msg[2], msg[3])
        elif tipo == "plano":
            self._receber_plano(msg[1], msg[2])
        elif tipo == "falha":
            self.lbl_status.configure(text=f"Não foi possível ler a pasta: {msg[1]}")
            self._terminar()
        elif tipo == "opcoes" and msg[1] == self._idx:
            self._receber_opcoes(msg[2], msg[3])
        elif tipo == "dados" and msg[1] == self._idx:
            self._buscando_dados.discard(msg[2])
            self._dados[msg[2]] = msg[3]

            if self._esperando_dados and msg[2] == self._escolha:
                self._esperando_dados = False
                self._cadastrar(self._revisar_pendente)

    # ----- fluxo -----

    def _mostrar_resumo(self, arquivos, intrusos, ja_existiam):
        """Cartões por tipo (já marcados) e os «intrusos» já separados."""
        self._arquivos = arquivos
        self._intrusos = intrusos
        self._ja_existiam = ja_existiam
        self._incluidos = set()
        self.vars_tipo = {}
        contagem = {}

        for arquivo in arquivos + [a for a, _ in intrusos]:
            contagem[arquivo["categoria"]] = contagem.get(arquivo["categoria"], 0) + 1

        nome_pasta = os.path.basename(self._raiz) or self._raiz

        if not arquivos and not intrusos:
            self.lbl_status.configure(
                text="Nenhuma mídia nova encontrada nessa pasta"
                + (f" ({ja_existiam} arquivo(s) já estavam no catálogo)."
                   if ja_existiam else "."))
            self._planos = []
            self._terminar()
            return

        self.meio.pack_forget()
        self.barra.master.pack_forget()

        for botao in (self.btn_pausar, self.btn_pular, self.btn_revisar):
            botao.pack_forget()

        self.lbl_status.configure(
            text="Marque o que entra no catálogo. Os arquivos originais não "
                 "são movidos, renomeados nem apagados."
            + (f" {ja_existiam} arquivo(s) já cadastrados foram deixados de lado."
               if ja_existiam else ""))

        painel = ttk.Frame(self.corpo, style="Escuro.TFrame")
        painel.pack(fill="both", expand=True, before=self.rodape)
        self.painel_resumo = painel
        tk.Label(
            painel, text=f"Encontrado em «{nome_pasta}»:", bg=FUNDO_CARD,
            fg="white", font=("Segoe UI", 12, "bold")
        ).pack(anchor="w", pady=(4, 10))

        linha = ttk.Frame(painel, style="Escuro.TFrame")
        linha.pack(anchor="w", fill="x")
        self._cartoes = {}

        for categoria, rotulo, icone, descricao, padrao in TIPOS_BIBLIOTECA:
            qtd = contagem.get(categoria, 0)
            var = tk.BooleanVar(value=padrao and qtd > 0)
            self.vars_tipo[categoria] = var
            cartao = tk.Frame(
                linha, bg="#1c1c1c", width=px(196), height=px(140),
                highlightthickness=px(3), cursor="hand2" if qtd else "")
            cartao.pack(side="left", padx=(0, px(14)))
            cartao.pack_propagate(False)
            topo = tk.Frame(cartao, bg="#1c1c1c")
            topo.pack(fill="x", padx=px(12), pady=(px(10), 0))
            lbl_icone = tk.Label(topo, text=icone, bg="#1c1c1c",
                                 font=("Segoe UI Symbol", 20, "bold"))
            lbl_icone.pack(side="left")
            lbl_marca = tk.Label(topo, bg="#1c1c1c", font=("Segoe UI Symbol", 15))
            lbl_marca.pack(side="right")
            lbl_nome = tk.Label(cartao, text=rotulo, bg="#1c1c1c", fg="white",
                                font=("Segoe UI", 13, "bold"), anchor="w")
            lbl_nome.pack(fill="x", padx=px(12), pady=(px(8), 0))
            lbl_desc = tk.Label(cartao, text=descricao, bg="#1c1c1c",
                                fg=COR_APAGADA, font=("Segoe UI", 8), anchor="w")
            lbl_desc.pack(fill="x", padx=px(12))
            lbl_qtd = tk.Label(cartao, text=f"{qtd} arquivo(s)", bg="#1c1c1c",
                               font=("Segoe UI", 10, "bold"), anchor="w")
            lbl_qtd.pack(fill="x", padx=px(12), pady=(px(4), 0))
            self._cartoes[categoria] = (cartao, lbl_icone, lbl_marca, lbl_qtd, qtd)

            if qtd:
                for widget in (cartao, topo, lbl_icone, lbl_marca, lbl_nome,
                               lbl_desc, lbl_qtd):
                    widget.bind("<Button-1>",
                                lambda e, c=categoria: self._alternar_tipo(c))

        if contagem.get("Imagens") and not self.vars_tipo["Imagens"].get():
            tk.Label(
                painel, bg=FUNDO_CARD, fg=COR_APAGADA, font=("Segoe UI", 9),
                text="Imagens vêm desmarcadas porque costumam ser capas e "
                     "fotos soltas. Clique no cartão para incluir."
            ).pack(anchor="w", pady=(px(8), 0))

        if intrusos:
            tk.Label(
                painel, bg=FUNDO_CARD, fg=COR_APAGADA, font=("Segoe UI", 10),
                text="Separados automaticamente (tipo diferente do resto da pasta):"
            ).pack(anchor="w", pady=(px(16), px(6)))
            lista = ttk.Frame(painel, style="Escuro.TFrame")
            lista.pack(fill="x")
            limite = 6

            for i, (arquivo, motivo) in enumerate(intrusos[:limite]):
                linha_i = tk.Frame(lista, bg="#1c1c1c")
                linha_i.pack(fill="x", pady=(0, px(6)))
                textos = tk.Frame(linha_i, bg="#1c1c1c")
                textos.pack(side="left", fill="x", expand=True,
                            padx=px(14), pady=px(6))
                tk.Label(textos, text=arquivo["rel"], bg="#1c1c1c", fg="white",
                         font=("Segoe UI", 10, "bold"), anchor="w").pack(fill="x")
                tk.Label(textos, text=motivo, bg="#1c1c1c", fg=COR_APAGADA,
                         font=("Segoe UI", 8), anchor="w").pack(fill="x")
                botao = ttk.Button(linha_i, text="Incluir", style="Escuro.TButton")
                botao.configure(command=lambda j=i, b=botao: self._alternar_intruso(j, b))
                botao.pack(side="right", padx=px(10))

            if len(intrusos) > limite:
                tk.Label(
                    painel, bg=FUNDO_CARD, fg=COR_APAGADA, font=("Segoe UI", 9),
                    text=f"+ {len(intrusos) - limite} outro(s) separado(s) "
                         "do mesmo jeito."
                ).pack(anchor="w")

        self.btn_fundo.configure(command=self._comecar)
        self.btn_cancelar.configure(command=self.destroy)
        self._atualizar_resumo()

    def _alternar_tipo(self, categoria):
        var = self.vars_tipo[categoria]
        var.set(not var.get())
        self._atualizar_resumo()

    def _alternar_intruso(self, j, botao):
        if j in self._incluidos:
            self._incluidos.discard(j)
            botao.configure(text="Incluir")
        else:
            self._incluidos.add(j)
            botao.configure(text="✓ Incluído")

        self._atualizar_resumo()

    def _arquivos_escolhidos(self):
        marcados = {c for c, v in self.vars_tipo.items() if v.get()}
        escolhidos = [a for a in self._arquivos if a["categoria"] in marcados]
        escolhidos += [a for j, (a, _) in enumerate(self._intrusos)
                       if j in self._incluidos]
        return escolhidos

    def _atualizar_resumo(self):
        for categoria, (cartao, icone, marca, qtd_lbl, qtd) in self._cartoes.items():
            ligado = self.vars_tipo[categoria].get()
            cor = COR_DESTAQUE if ligado else "#333333"
            cartao.configure(highlightbackground=cor, highlightcolor=cor)
            icone.configure(fg=COR_DESTAQUE if ligado else COR_APAGADA)
            marca.configure(text="☑" if ligado else "☐",
                            fg="white" if ligado else COR_APAGADA)
            qtd_lbl.configure(fg="white" if ligado else COR_APAGADA)

        total = len(self._arquivos_escolhidos())
        self.btn_fundo.configure(
            text=f"Importar {total} arquivo(s)",
            state="normal" if total else "disabled")

    def _comecar(self):
        escolhidos = self._arquivos_escolhidos()

        if not escolhidos:
            return

        self.painel_resumo.destroy()
        self.barra.master.pack(fill="x", pady=(0, 10), before=self.meio_ancora)
        self.meio.pack(fill="both", expand=True, before=self.rodape)
        self.btn_pausar.pack(side="left", before=self.btn_cancelar)
        self.btn_pular.pack(side="left", padx=(px(40), 0), after=self.btn_cancelar)
        self.btn_revisar.pack(side="left", padx=(8, 0), after=self.btn_pular)
        self.btn_cancelar.configure(command=self._cancelar)
        self.btn_fundo.configure(text="Rodar em 2º plano", state="normal",
                                 command=self._alternar_segundo_plano)
        self.lbl_status.configure(text="Organizando os itens…")
        threading.Thread(
            target=self._trabalho_planejar,
            args=(escolhidos, self._raiz, self._catalogo, self._ja_existiam),
            daemon=True).start()

    def _receber_plano(self, planos, ja_existiam):
        self._planos = planos
        self._contagem["ja_existiam"] = ja_existiam

        if not planos:
            self.lbl_status.configure(
                text="Nenhuma mídia nova encontrada nessa pasta"
                + (f" ({ja_existiam} arquivo(s) já estavam no catálogo)."
                   if ja_existiam else "."))
            self._terminar()
            return

        self.lbl_status.configure(
            text=f"{len(planos)} item(ns) encontrados em "
                 f"«{os.path.basename(self._raiz) or self._raiz}». "
                 "Cada um é cadastrado com o que o app encontrar.")

        for plano in planos:
            self.lista.insert("end", f"  ·  {plano['origem']}")
            self.lista.itemconfigure("end", foreground=COR_APAGADA)

        self._proximo()

    def _proximo(self):
        self._parar_contagem()
        self._idx += 1
        self._desenhar_progresso()

        if self._idx >= len(self._planos) or self._cancelamento.is_set():
            self._terminar()
            return

        plano = self._planos[self._idx]

        if plano.get("existente"):
            self._ja_no_catalogo(plano["existente"])
            return

        self._opcoes, self._escolha = [], None
        self._dados, self._buscando_dados = {}, set()
        self._esperando_dados = False
        self._marcar(self._idx, "⟳", "white")
        self.lista.selection_clear(0, "end")
        self.lista.selection_set(self._idx)
        self.lista.see(min(len(self._planos) - 1, self._idx + 3))
        self.lbl_arquivo.configure(text=plano["origem"])
        self.lbl_opcoes.configure(
            text=f"Buscando «{plano['nome']}»"
                 + (f" ({plano['tipo'].lower()})" if plano["tipo"] else "")
                 + "…")
        self.lbl_contagem.configure(text="")
        self._limpar_opcoes()
        self._habilitar_item(False)
        threading.Thread(
            target=self._trabalho_opcoes, args=(self._idx, plano),
            daemon=True).start()

    def _ja_no_catalogo(self, existente):
        self._contagem["no_catalogo"] += 1
        self._marcar(self._idx, "=", COR_APAGADA,
                     f"já no catálogo: {existente[1]}")
        self.after(1 if self._segundo_plano else 250, self._proximo)

    def _receber_opcoes(self, opcoes, melhor):
        self._opcoes, self._escolha = opcoes, melhor
        self._habilitar_item(True)

        if not opcoes:
            self.lbl_opcoes.configure(
                text="Nada encontrado: vai ser cadastrado só com o nome e "
                     "entrar em «Revisar depois».")
        elif melhor is None:
            self.lbl_opcoes.configure(
                text="Nenhuma opção confiável. Clique numa capa para usar, "
                     "ou deixe seguir: entra em «Revisar depois».")
        else:
            self.lbl_opcoes.configure(
                text="Opções encontradas (a melhor já vem escolhida):")

        self._desenhar_opcoes()

        if melhor is not None:
            self._pedir_dados(melhor)

        self._iniciar_contagem(
            SEGUNDOS_ESCOLHA_AUTO if opcoes else 1)

    def _pedir_dados(self, j):
        if j in self._dados or j in self._buscando_dados:
            return

        self._buscando_dados.add(j)
        threading.Thread(
            target=self._trabalho_dados,
            args=(self._idx, j, self._opcoes[j], self._planos[self._idx]["tipo"]),
            daemon=True).start()

    def _escolher(self, j):
        if j >= len(self._opcoes) or self._idx >= len(self._planos):
            return

        self._escolha = j
        self._desenhar_opcoes()
        self._pedir_dados(j)

        if not self._pausado:
            self._iniciar_contagem(1)

    def _iniciar_contagem(self, segundos):
        self._parar_contagem()
        self._restante = 0 if self._segundo_plano else segundos
        self._tique()

    def _parar_contagem(self):
        if self._job_contagem is not None:
            try:
                self.after_cancel(self._job_contagem)
            except tk.TclError:
                pass

            self._job_contagem = None

    def _tique(self):
        self._job_contagem = None

        if not widget_existe(self):
            return

        if self._pausado:
            self.lbl_contagem.configure(text="Pausado.")
            return

        if self._restante <= 0:
            self.lbl_contagem.configure(text="")
            self._confirmar()
            return

        self.lbl_contagem.configure(
            text=f"Segue sozinho em {self._restante} s…  "
                 "(clique numa capa para trocar)" if self._opcoes
            else f"Segue sozinho em {self._restante} s…")
        self._restante -= 1
        self._job_contagem = self.after(1000, self._tique)

    def _confirmar(self, revisar=False):
        if self._idx < 0 or self._idx >= len(self._planos):
            return

        self._parar_contagem()
        self._habilitar_item(False)
        self._revisar_pendente = revisar

        if self._escolha is not None and self._escolha not in self._dados:
            self._esperando_dados = True
            self._pedir_dados(self._escolha)
            self.lbl_contagem.configure(text="Baixando capa e detalhes…")
            return

        self._cadastrar(revisar)

    def _pular(self):
        if 0 <= self._idx < len(self._planos):
            self._contagem["pulados"] += 1
            self._marcar(self._idx, "–", COR_APAGADA)
            self._proximo()

    def _colecao_revisar_id(self):
        if self._colecao_revisar is None:
            existente = self.db._colecao_com_nome(COLECAO_REVISAR)
            self._colecao_revisar = existente or self.db.criar_colecao(
                COLECAO_REVISAR)

        return self._colecao_revisar

    def _cadastrar(self, revisar=False):
        plano = self._planos[self._idx]
        nome_base = separar_ano(plano["nome"])[0] or plano["nome"]
        dados = self._dados.get(self._escolha) if self._escolha is not None \
            else None
        revisar = revisar or dados is None

        def junta(chave, limite):
            return ", ".join((dados or {}).get(chave, [])[:limite])

        nome = (titulo_limpo_da_opcao(self._opcoes[self._escolha], nome_base)
                if dados else nome_base)
        ano = separar_ano(plano["nome"])[1]
        existente = self._catalogo.item_com_titulo(
            f"{nome} ({ano})" if ano else nome, plano["tipo"])

        if existente:
            self._ja_no_catalogo(existente)
            return

        capa = ""
        tipo_item = plano["tipo"]

        # O TMDB diz que é animação japonesa: cadastra como Anime.
        if dados and tipo_item in ("Série", "Filme") and eh_anime_tmdb(
                self._opcoes[self._escolha]):
            tipo_item = "Anime"

        if dados and dados.get("capa_bytes"):
            try:
                conteudo, ext = processar_capa(
                    dados["capa_bytes"], MODO_CAPA_PREENCHER)
                capa = gravar_capa_nova(conteudo, nome, ext)
            except (ValueError, OSError):
                capa = ""

        try:
            item_id = self.db.inserir(
                nome, codificar_grupos(plano["grupos"]), capa,
                junta("palavras_chave", MAX_PALAVRAS_CHAVE_AUTO),
                junta("generos", MAX_GENEROS_AUTO),
                participantes=junta("participantes", MAX_PARTICIPANTES_AUTO),
                sinopse=(dados or {}).get("sinopse", ""),
                tipo=tipo_item,
                diretor=junta("diretor", MAX_DIRETORES_AUTO) or plano["autor"],
                estudio=junta("estudio", MAX_ESTUDIOS_AUTO),
            )

            self._catalogo.registrar(
                item_id, nome, tipo_item, plano["caminhos"])

            if revisar:
                self.db.adicionar_item_colecao(self._colecao_revisar_id(), item_id)
        except (sqlite3.Error, ValueError) as erro:
            self._contagem["erros"] += 1
            self._marcar(self._idx, "✗", COR_ERRO_BUSCA, f"erro: {erro}")
            self._proximo()
            return

        if revisar:
            self._contagem["revisar"] += 1
            self._marcar(self._idx, "!", self.COR_ATENCAO, f"{nome} (revisar)")
        else:
            self._contagem["novos"] += 1
            self._marcar(self._idx, "✓", self.COR_OK, nome)

        # Em 2º plano a tela principal vai mostrando os itens novos.
        if self._segundo_plano and time.time() - self._ultima_atualizacao > 4:
            self._ultima_atualizacao = time.time()

            try:
                self.ao_terminar(None)
            except Exception:
                pass

        self._proximo()

    def _terminar(self):
        self._terminado = True
        self._parar_contagem()
        self._desenhar_progresso()
        c = self._contagem
        partes = [f"{c['novos'] + c['revisar']} cadastrado(s)"]

        if c["revisar"]:
            partes.append(f"{c['revisar']} para revisar")
        if c["pulados"]:
            partes.append(f"{c['pulados']} pulado(s)")
        if c["no_catalogo"]:
            partes.append(f"{c['no_catalogo']} item(ns) já estavam no catálogo")
        if c["ja_existiam"]:
            partes.append(f"{c['ja_existiam']} arquivo(s) já cadastrados")
        if c["erros"]:
            partes.append(f"{c['erros']} com erro")

        if self._planos:
            self.lbl_status.configure(text="Pronto: " + " · ".join(partes) + ".")

        self.lbl_arquivo.configure(text="Importação concluída" if self._planos
                                   else "Nada para importar")
        self.lbl_opcoes.configure(text="")
        self.lbl_contagem.configure(text="")
        self._limpar_opcoes()

        for botao in (self.btn_pausar, self.btn_pular, self.btn_revisar):
            botao.pack_forget()

        self.btn_cancelar.configure(text="Fechar", command=self.destroy)

        if c["revisar"]:
            self.btn_fundo.configure(
                text="Ver itens para revisar",
                command=lambda: self._fechar_e(self._colecao_revisar))
        else:
            self.btn_fundo.pack_forget()

        if self._segundo_plano:
            self._alternar_segundo_plano()

        if c["novos"] or c["revisar"]:
            try:
                self.ao_terminar(None)
            except Exception:
                pass

            notificar("Biblioteca importada: " + " · ".join(partes) + ".",
                      "ok", chave="biblioteca")

    def _fechar_e(self, colecao_id):
        self.destroy()

        try:
            self.ao_terminar(colecao_id)
        except Exception:
            pass

    # ----- controles -----

    def _alternar_pausa(self):
        self._pausado = not self._pausado
        self.btn_pausar.configure(text="Continuar" if self._pausado else "Pausar")

        if not self._pausado and self._opcoes is not None \
                and self._job_contagem is None and not self._esperando_dados \
                and 0 <= self._idx < len(self._planos) \
                and str(self.btn_pular.cget("state")) != "disabled":
            self._iniciar_contagem(1)
        elif self._pausado:
            self._parar_contagem()
            self.lbl_contagem.configure(text="Pausado.")

    def _cancelar(self):
        if self._terminado or not self._planos:
            self._cancelamento.set()
            self.destroy()
            return

        if not messagebox.askyesno(
            "Cancelar importação",
            "Parar a importação? O que já foi cadastrado continua no catálogo.",
            parent=self
        ):
            return

        self._cancelamento.set()
        self._parar_contagem()
        self._idx = len(self._planos)
        self._terminar()

    def _alternar_segundo_plano(self):
        self._segundo_plano = not self._segundo_plano

        if self._segundo_plano:
            self.meio.pack_forget()
            self.lbl_status.pack_forget()

            for botao in (self.btn_pular, self.btn_revisar):
                botao.pack_forget()

            self.btn_fundo.configure(text="Ver detalhes")
            self.lbl_titulo.configure(text="⟳ Importando biblioteca")
            self.minsize(px(420), px(110))
            largura, altura = px(620), px(130)

            try:
                mestre = self.master
                x = mestre.winfo_rootx() + mestre.winfo_width() - largura - px(20)
                y = mestre.winfo_rooty() + mestre.winfo_height() - altura - px(20)
                self.geometry(f"{largura}x{altura}+{max(0, x)}+{max(0, y)}")
            except tk.TclError:
                self.geometry(f"{largura}x{altura}")

            if self._job_contagem is not None and not self._pausado:
                self._iniciar_contagem(0)
        else:
            self.lbl_titulo.configure(text="Importar biblioteca")
            self.lbl_status.pack(anchor="w", pady=(2, 8), after=self.lbl_titulo.master)
            self.meio.pack(fill="both", expand=True, before=self.rodape)

            if not self._terminado:
                self.btn_pular.pack(side="left", padx=(px(40), 0), after=self.btn_cancelar)
                self.btn_revisar.pack(side="left", padx=(8, 0), after=self.btn_pular)
                self.btn_fundo.configure(text="Rodar em 2º plano")

            self.minsize(px(760), px(520))
            self.geometry(px_geo("1000x640"))
            centralizar_janela(self, self.master)

    def _habilitar_item(self, ativo):
        estado = "normal" if ativo else "disabled"

        for botao in (self.btn_pular, self.btn_revisar):
            botao.configure(state=estado)

    # ----- desenho -----

    def _marcar(self, idx, simbolo, cor, texto=None):
        plano = self._planos[idx]
        self.lista.delete(idx)
        self.lista.insert(idx, f"  {simbolo}  {texto or plano['origem']}")
        self.lista.itemconfigure(idx, foreground=cor)

    def _desenhar_progresso(self):
        total = len(self._planos)
        feitos = min(max(self._idx, 0), total) if not self._terminado else total
        largura = max(1, self.barra.winfo_width())
        self.barra.delete("all")

        if total:
            self.barra.create_rectangle(
                0, 0, int(largura * feitos / total), px(10),
                fill=COR_DESTAQUE, width=0)

        texto = f"{feitos} de {total}" if total else ""

        if self._contagem["revisar"]:
            texto += f" · {self._contagem['revisar']} para revisar"

        self.lbl_progresso.configure(text=texto)

    def _limpar_opcoes(self):
        self._fotos = []

        ativo = 0 <= self._idx < len(self._planos) and not self._terminado

        for slot, canvas, nome, legenda in self.slots:
            canvas.delete("all")
            canvas.configure(
                highlightbackground=FUNDO_CARD,
                bg="#222222" if ativo else FUNDO_CARD)
            nome.configure(text="")
            legenda.configure(text="")

        if ativo:
            _, canvas, _, _ = self.slots[0]
            canvas.create_text(
                px(self.TAM_OPCAO[0]) // 2, px(self.TAM_OPCAO[1]) // 2,
                text="buscando…", fill=COR_APAGADA, font=("Segoe UI", 10))

    def _desenhar_opcoes(self):
        self._fotos = []
        largura, altura = (px(v) for v in self.TAM_OPCAO)

        for i, (slot, canvas, nome, legenda) in enumerate(self.slots):
            canvas.delete("all")

            if i >= len(self._opcoes):
                canvas.configure(highlightbackground=FUNDO_CARD, bg=FUNDO_CARD)
                nome.configure(text="")
                legenda.configure(text="")
                continue

            opcao = self._opcoes[i]
            canvas.configure(bg="#222222")
            foto = None

            if PIL_DISPONIVEL and opcao.get("miniatura"):
                try:
                    with Image.open(io.BytesIO(opcao["miniatura"])) as im:
                        foto = ImageTk.PhotoImage(
                            enquadrar_capa_auto(im, (largura, altura)))
                except Exception:
                    foto = None

            if foto is not None:
                canvas.create_image(0, 0, image=foto, anchor="nw")
                self._fotos.append(foto)
            else:
                canvas.create_text(
                    largura // 2, altura // 2, text="(sem capa)",
                    fill=COR_APAGADA, font=("Segoe UI", 9))

            escolhida = i == self._escolha
            canvas.configure(
                highlightbackground=COR_DESTAQUE if escolhida else FUNDO_CARD)
            pct = opcao.get("porcentagem") or pontos_para_porcentagem(
                opcao.get("pontos"))
            selo = f"✓ {pct}%" if escolhida else f"{pct}%"
            x2 = px(10) + px(9) * len(selo)
            canvas.create_rectangle(
                px(6), px(6), x2, px(26),
                fill=COR_DESTAQUE if escolhida else "#000000", width=0)
            canvas.create_text(
                px(10), px(16), text=selo, anchor="w", fill="white",
                font=("Segoe UI", 9, "bold"))

            fonte = dict(FONTES_METADADOS).get(opcao.get("fonte"), "")
            fonte = fonte.split(" ")[0] if fonte else ""
            descricao = (opcao.get("descricao") or "").strip()
            partes = [p for p in (
                descricao[:60] if descricao else "",
                str(opcao.get("ano") or "") if opcao.get("ano") and
                str(opcao.get("ano")) not in descricao else "",
                fonte) if p]
            nome.configure(text=opcao.get("titulo", ""))
            legenda.configure(text=" · ".join(partes))

    def _ao_destruir(self, evento):
        if evento.widget is self:
            self._cancelamento.set()
            self._parar_contagem()


class JanelaImportarPasta(tk.Toplevel):
    """
    Importa uma pasta inteira para o catálogo com prévia editável.

    Só LÊ o disco (os arquivos originais nunca são movidos, renomeados
    ou apagados). A varredura roda numa thread; a janela só recebe
    resultados pela fila e mostra progresso e botão Cancelar.

    ao_importar(grupos, nome_sugerido, pasta_raiz) é chamado, na thread
    principal, com a estrutura [[grupo, [(rótulo, caminho)]]] das linhas
    marcadas. `grupos_atuais` (do item aberto no cadastro) é usado só para
    marcar como duplicados os caminhos que ele já contém.
    """

    LOTE_PREVIA = 400

    def __init__(
        self, master, db, ao_importar, grupos_atuais=None, pasta_inicial=None,
        texto_botao="Importar selecionados"
    ):
        super().__init__(master)
        configurar_tema_escuro(self)
        self.configure(bg=FUNDO_CARD)
        self.db = db
        self.ao_importar = ao_importar
        self.grupos_atuais = grupos_atuais or []
        self._fila = queue.Queue()
        self._cancelamento = threading.Event()
        self._job = None
        self._job_previa = None
        self._varrendo = False
        self._arquivos = []
        self._avisos = []
        self._linhas = []
        self._ordem_grupos = []
        self._editou = False
        self._raiz = ""

        self.title("Importar pasta")
        self.geometry(px_geo("1000x680"))
        self.minsize(px(720), px(480))
        self.transient(master)
        self.protocol("WM_DELETE_WINDOW", self._fechar)
        self.bind("<Destroy>", self._ao_destruir, add="+")

        corpo = ttk.Frame(self, padding=14, style="Escuro.TFrame")
        corpo.pack(fill="both", expand=True)
        ttk.Label(
            corpo, text="Importar pasta", style="EscuroTitulo.TLabel"
        ).pack(anchor="w")
        ttk.Label(
            corpo, style="EscuroCinza.TLabel", wraplength=px(900),
            text="Os arquivos originais não são movidos, renomeados nem "
                 "apagados: o catálogo só guarda os caminhos."
        ).pack(anchor="w", pady=(0, 8))

        linha = ttk.Frame(corpo, style="Escuro.TFrame")
        linha.pack(fill="x")
        self.var_raiz = tk.StringVar(value=pasta_inicial or "")
        self.entry_raiz = ttk.Entry(
            linha, textvariable=self.var_raiz, style="Escuro.TEntry"
        )
        self.entry_raiz.pack(side="left", fill="x", expand=True, padx=(0, 8))
        self.entry_raiz.bind("<Return>", lambda e: self._analisar())
        self.btn_escolher = ttk.Button(
            linha, text="Escolher pasta...", style="Escuro.TButton",
            command=self._escolher
        )
        self.btn_escolher.pack(side="left")

        opcoes = ttk.Frame(corpo, style="Escuro.TFrame")
        opcoes.pack(fill="x", pady=(8, 0))
        self.var_recursivo = tk.BooleanVar(value=True)
        ttk.Checkbutton(
            opcoes, text="Incluir subpastas", style="Escuro.TCheckbutton",
            variable=self.var_recursivo
        ).pack(side="left")

        self.vars_categoria = {}

        for categoria in CATEGORIAS_ARQUIVO:
            var = tk.BooleanVar(value=categoria in CATEGORIAS_PADRAO)
            self.vars_categoria[categoria] = var
            ttk.Checkbutton(
                opcoes, text=categoria, style="Escuro.TCheckbutton",
                variable=var, command=self._reaplicar
            ).pack(side="left", padx=(12, 0))

        self.var_extras = tk.StringVar()
        ttk.Label(
            opcoes, text="Outras extensões:", style="Escuro.TLabel"
        ).pack(side="left", padx=(16, 4))
        self.entry_extras = ttk.Entry(
            opcoes, textvariable=self.var_extras, width=14,
            style="Escuro.TEntry"
        )
        self.entry_extras.pack(side="left")
        self.entry_extras.bind("<FocusOut>", lambda e: self._reaplicar())
        self.entry_extras.bind("<Return>", lambda e: self._reaplicar())

        linha2 = ttk.Frame(corpo, style="Escuro.TFrame")
        linha2.pack(fill="x", pady=(8, 0))
        ttk.Label(
            linha2, text="Agrupar por:", style="Escuro.TLabel"
        ).pack(side="left")
        self.var_modo = tk.StringVar(value=MODOS_AGRUPAMENTO[0][1])
        self.combo_modo = ttk.Combobox(
            linha2, state="readonly", style="Escuro.TCombobox", width=34,
            textvariable=self.var_modo,
            values=[rotulo for _, rotulo in MODOS_AGRUPAMENTO]
        )
        self.combo_modo.pack(side="left", padx=8)
        self.combo_modo.bind("<<ComboboxSelected>>", lambda e: self._reaplicar())

        self.btn_analisar = ttk.Button(
            linha2, text="Analisar pasta", style="Destaque.TButton",
            command=self._analisar
        )
        self.btn_analisar.pack(side="left", padx=(8, 0))
        self.btn_cancelar_scan = ttk.Button(
            linha2, text="Cancelar análise", style="Escuro.TButton",
            command=self._cancelar_varredura, state="disabled"
        )
        self.btn_cancelar_scan.pack(side="left", padx=8)
        self.progresso = ttk.Progressbar(
            linha2, mode="indeterminate", length=140,
            style="Escuro.Horizontal.TProgressbar"
        )
        self.progresso.pack(side="left", padx=8)

        self.var_status = tk.StringVar(
            value="Escolha uma pasta e clique em «Analisar pasta»."
        )
        ttk.Label(
            corpo, textvariable=self.var_status, style="Escuro.TLabel",
            wraplength=px(940)
        ).pack(anchor="w", pady=(8, 4))

        area = ttk.Frame(corpo, style="Escuro.TFrame")
        area.pack(fill="both", expand=True)
        area.rowconfigure(0, weight=1)
        area.columnconfigure(0, weight=1)
        colunas = ("grupo", "rotulo", "arquivo", "tamanho", "estado")
        self.arvore = ttk.Treeview(
            area, columns=colunas, style="Escuro.Treeview",
            selectmode="extended", show="tree headings"
        )
        self.arvore.heading("#0", text="✓")
        self.arvore.column("#0", width=48, stretch=False)

        for col, titulo, largura in (
            ("grupo", "Grupo / temporada", 170), ("rotulo", "Rótulo", 260),
            ("arquivo", "Arquivo (caminho relativo)", 300),
            ("tamanho", "Tamanho", 80), ("estado", "Situação", 160)
        ):
            self.arvore.heading(col, text=titulo)
            self.arvore.column(
                col, width=largura, stretch=col in ("rotulo", "arquivo")
            )

        self.arvore.tag_configure("duplicado", foreground="#e0a030")
        self.arvore.tag_configure("erro", foreground="#ff6b6b")
        self.arvore.grid(row=0, column=0, sticky="nsew")
        vs = ttk.Scrollbar(area, orient="vertical", command=self.arvore.yview)
        vs.grid(row=0, column=1, sticky="ns")
        hs = ttk.Scrollbar(
            area, orient="horizontal", command=self.arvore.xview
        )
        hs.grid(row=1, column=0, sticky="ew")
        self.arvore.configure(yscrollcommand=vs.set, xscrollcommand=hs.set)
        self.arvore.bind("<Button-1>", self._clique)
        self.arvore.bind("<Double-Button-1>", self._duplo_clique)
        self.arvore.bind("<space>", self._alternar_selecao)
        self.arvore.bind("<<TreeviewSelect>>", self._atualizar_detalhe)
        instalar_roda_local(self)

        self.var_detalhe = tk.StringVar(value="")
        ttk.Label(
            corpo, textvariable=self.var_detalhe, style="EscuroCinza.TLabel",
            wraplength=px(940)
        ).pack(anchor="w", pady=(4, 0))

        edicao = ttk.Frame(corpo, style="Escuro.TFrame")
        edicao.pack(fill="x", pady=(6, 0))

        for texto, comando in (
            ("Marcar todos", lambda: self._marcar_todos(True)),
            ("Desmarcar todos", lambda: self._marcar_todos(False)),
            ("Alternar selecionados", self._alternar_selecao),
            ("Mover para grupo...", self._mover_para_grupo),
            ("Renomear grupo...", self._renomear_grupo),
            ("Editar rótulo...", self._editar_rotulo),
            ("Reordenar (natural)", self._reordenar_natural),
        ):
            ttk.Button(
                edicao, text=texto, style="Escuro.TButton", command=comando
            ).pack(side="left", padx=(0, 6))

        destino = ttk.Frame(corpo, style="Escuro.TFrame")
        destino.pack(fill="x", pady=(8, 0))
        self.var_contagem = tk.StringVar(value="")
        ttk.Label(
            destino, textvariable=self.var_contagem, style="Escuro.TLabel"
        ).pack(side="left")
        self.btn_importar = ttk.Button(
            destino, text=texto_botao, style="Destaque.TButton",
            command=self._confirmar, state="disabled"
        )
        self.btn_importar.pack(side="right")
        ttk.Button(
            destino, text="Cancelar", style="Escuro.TButton",
            command=self._fechar
        ).pack(side="right", padx=8)

        self.entry_raiz.focus_set()

        if pasta_inicial:
            self.after(50, self._analisar)

    # ----- varredura -----

    def _escolher(self):
        if self._varrendo:
            return

        pasta = filedialog.askdirectory(
            parent=self, mustexist=True, title="Escolha a pasta a importar"
        )

        if pasta:
            self.var_raiz.set(pasta)
            self._analisar()

    def _modo_atual(self):
        for chave, rotulo in MODOS_AGRUPAMENTO:
            if rotulo == self.var_modo.get():
                return chave

        return MODO_AGRUPAR_AUTO

    def _extras(self):
        return [e for e in re.split(r"[,\s;]+", self.var_extras.get()) if e]

    def _analisar(self):
        if self._varrendo:
            return

        raiz = self.var_raiz.get().strip()

        if not raiz or not os.path.isdir(raiz):
            messagebox.showwarning(
                "Pasta inválida", "Escolha uma pasta existente.", parent=self
            )
            return

        if self._editou and self._linhas and not messagebox.askyesno(
            "Refazer análise",
            "Suas edições na prévia serão perdidas. Continuar?", parent=self
        ):
            return

        self._raiz = raiz
        self._cancelamento.clear()
        self._varrendo = True
        self._editou = False
        self._arquivos, self._linhas = [], []
        self._limpar_arvore()
        self._definir_estado(True)
        self.var_status.set("Analisando a pasta...")
        recursivo = self.var_recursivo.get()

        def tarefa():
            try:
                resultado = varrer_pasta(
                    raiz, recursivo=recursivo,
                    cancelamento=self._cancelamento,
                    ao_progresso=lambda n, p: self._fila.put(("prog", n, p)),
                )
                self._fila.put(("fim", resultado))
            except Exception as erro:  # a thread nunca morre calada
                self._fila.put(("erro", str(erro)))

        threading.Thread(target=tarefa, daemon=True).start()
        self._job = self.after(60, self._verificar_fila)

    def _cancelar_varredura(self):
        self._cancelamento.set()
        self.var_status.set("Cancelando...")

    def _verificar_fila(self):
        self._job = None

        try:
            while True:
                msg = self._fila.get_nowait()

                if msg[0] == "prog":
                    self.var_status.set(
                        f"Analisando... {msg[1]} arquivo(s) encontrados "
                        f"(em {os.path.basename(msg[2]) or msg[2]})"
                    )
                elif msg[0] == "erro":
                    self._varrendo = False
                    self._definir_estado(False)
                    self.var_status.set(f"Falha na análise: {msg[1]}")
                    return
                elif msg[0] == "fim":
                    self._varrendo = False
                    self._definir_estado(False)
                    resultado = msg[1]
                    self._arquivos = resultado["arquivos"]
                    self._avisos = resultado["avisos"]
                    self._reaplicar(
                        cancelado=resultado["cancelado"], forcar=True
                    )
                    return
        except queue.Empty:
            pass

        self._job = self.after(80, self._verificar_fila)

    def _definir_estado(self, varrendo):
        estado = "disabled" if varrendo else "normal"

        for w in (self.btn_analisar, self.btn_escolher):
            w.configure(state=estado)

        self.entry_raiz.configure(state=estado)
        self.btn_cancelar_scan.configure(
            state="normal" if varrendo else "disabled"
        )

        if varrendo:
            self.btn_importar.configure(state="disabled")
            self.progresso.start(12)
        else:
            self.progresso.stop()

    # ----- prévia -----

    def _caminhos_cadastrados(self):
        mapa = self.db.mapa_caminhos()

        for _, arquivos in self.grupos_atuais:
            for _, caminho in arquivos:
                try:
                    mapa.setdefault(
                        normalizar_caminho_local(caminho),
                        (None, "o item que você está editando")
                    )
                except (OSError, ValueError, RuntimeError):
                    pass

        return mapa

    def _reaplicar(self, cancelado=False, forcar=False):
        """Refaz a prévia a partir da varredura (sem reler o disco)."""
        if self._varrendo or not self._arquivos and not forcar:
            return

        if self._editou and not forcar and not messagebox.askyesno(
            "Refazer prévia",
            "Suas edições na prévia serão perdidas. Continuar?", parent=self
        ):
            return

        categorias = [c for c, v in self.vars_categoria.items() if v.get()]
        arquivos = filtrar_arquivos(self._arquivos, categorias, self._extras())
        self._linhas, self._ordem_grupos, modo = montar_linhas_importacao(
            arquivos, self._modo_atual(), self._caminhos_cadastrados()
        )
        self._editou = False
        self._desenhar_previa()
        ignorados = len(self._arquivos) - len(arquivos)
        texto = (
            f"{len(arquivos)} arquivo(s) na prévia"
            + (f" ({ignorados} ocultos pelo filtro de tipos)"
               if ignorados else "")
            + "."
        )

        if cancelado:
            texto = "Análise cancelada — resultado parcial. " + texto

        if self._avisos:
            texto += f" {len(self._avisos)} aviso(s): " + self._avisos[0]

        self.var_status.set(texto)

    def _limpar_arvore(self):
        cancelar_job(self, self._job_previa)
        self._job_previa = None
        self.arvore.delete(*self.arvore.get_children())
        self._atualizar_contagem()

    def _desenhar_previa(self):
        self._limpar_arvore()
        self._inserir_lote(0)

    def _inserir_lote(self, inicio):
        self._job_previa = None

        for i in range(inicio, min(inicio + self.LOTE_PREVIA, len(self._linhas))):
            self._inserir_linha(i)

        if inicio + self.LOTE_PREVIA < len(self._linhas):
            self._job_previa = self.after(
                10, self._inserir_lote, inicio + self.LOTE_PREVIA
            )

        self._atualizar_contagem()

    def _valores(self, linha):
        situacao = {"novo": "Novo", "duplicado": "Duplicado: ",
                    "erro": "Erro: "}[linha["estado"]]

        if linha["estado"] != "novo":
            situacao += linha["detalhe"]

        return (
            linha["grupo"] or SEM_PASTA_LABEL, linha["rotulo"], linha["rel"],
            formatar_tamanho(linha["tamanho"]), situacao
        )

    def _inserir_linha(self, i):
        linha = self._linhas[i]
        self.arvore.insert(
            "", "end", iid=str(i), text="☑" if linha["selecionado"] else "☐",
            values=self._valores(linha),
            tags=(linha["estado"],) if linha["estado"] != "novo" else ()
        )

    def _atualizar_linha(self, i):
        if self.arvore.exists(str(i)):
            linha = self._linhas[i]
            self.arvore.item(
                str(i), text="☑" if linha["selecionado"] else "☐",
                values=self._valores(linha)
            )

    def _atualizar_contagem(self):
        novos = sum(1 for l in self._linhas if l["estado"] == "novo")
        dup = sum(1 for l in self._linhas if l["estado"] == "duplicado")
        erros = sum(1 for l in self._linhas if l["estado"] == "erro")
        marcados = sum(
            1 for l in self._linhas if l["selecionado"] and l["estado"] != "erro"
        )
        grupos = len({l["grupo"] for l in self._linhas if l["selecionado"]
                      and l["estado"] != "erro"})
        self.var_contagem.set(
            f"{len(self._linhas)} encontrados · {novos} novos · "
            f"{dup} duplicados · {erros} com erro · "
            f"{marcados} marcados em {grupos} grupo(s)"
        )

        if not self._varrendo:
            self.btn_importar.configure(
                state="normal" if marcados else "disabled"
            )

    # ----- edição da prévia -----

    def _indices_selecionados(self):
        return [int(i) for i in self.arvore.selection()]

    def _clique(self, evento):
        if self.arvore.identify_region(evento.x, evento.y) == "tree":
            iid = self.arvore.identify_row(evento.y)

            if iid:
                self._alternar([int(iid)])
                return "break"

    def _alternar_selecao(self, evento=None):
        self._alternar(self._indices_selecionados())
        return "break"

    def _alternar(self, indices):
        for i in indices:
            linha = self._linhas[i]

            if linha["estado"] == "erro":
                continue

            linha["selecionado"] = not linha["selecionado"]
            self._atualizar_linha(i)

        self._editou = True
        self._atualizar_contagem()

    def _marcar_todos(self, valor):
        for i, linha in enumerate(self._linhas):
            if linha["estado"] != "erro":
                linha["selecionado"] = valor and linha["estado"] == "novo"
                self._atualizar_linha(i)

        self._editou = True
        self._atualizar_contagem()

    def _atualizar_detalhe(self, evento=None):
        indices = self._indices_selecionados()

        if len(indices) == 1:
            self.var_detalhe.set(self._linhas[indices[0]]["caminho"])
        else:
            self.var_detalhe.set(
                f"{len(indices)} linhas selecionadas" if indices else ""
            )

    def _duplo_clique(self, evento):
        if self.arvore.identify_region(evento.x, evento.y) == "cell":
            coluna = self.arvore.identify_column(evento.x)

            if coluna == "#1":
                self._renomear_grupo()
            elif coluna == "#2":
                self._editar_rotulo()

    def _editar_rotulo(self):
        indices = self._indices_selecionados()

        if len(indices) != 1:
            messagebox.showinfo(
                "Editar rótulo", "Selecione uma única linha.", parent=self
            )
            return

        linha = self._linhas[indices[0]]
        novo = pedir_texto(self, "Editar rótulo", "Rótulo:", linha["rotulo"])

        if novo is not None and limpar_rotulo_arquivo(novo):
            linha["rotulo"] = limpar_rotulo_arquivo(novo)
            self._editou = True
            self._atualizar_linha(indices[0])

    def _renomear_grupo(self):
        indices = self._indices_selecionados()

        if not indices:
            return

        atual = self._linhas[indices[0]]["grupo"]
        novo = pedir_texto(
            self, "Renomear grupo",
            "Novo nome do grupo (vazio = arquivos soltos):", atual or ""
        )

        if novo is None:
            return

        novo = limpar_rotulo_arquivo(novo) or None
        self._aplicar_grupo(
            [i for i, l in enumerate(self._linhas) if l["grupo"] == atual],
            novo
        )

    def _mover_para_grupo(self):
        indices = self._indices_selecionados()

        if not indices:
            messagebox.showinfo(
                "Mover", "Selecione as linhas a mover.", parent=self
            )
            return

        existentes = ", ".join(
            g for g in self._ordem_grupos if g
        )[:200]
        novo = pedir_texto(
            self, "Mover para grupo",
            "Nome do grupo de destino (novo ou existente"
            + (f": {existentes}" if existentes else "") + "):", ""
        )

        if novo is not None:
            self._aplicar_grupo(indices, limpar_rotulo_arquivo(novo) or None)

    def _aplicar_grupo(self, indices, grupo):
        for i in indices:
            self._linhas[i]["grupo"] = grupo
            self._atualizar_linha(i)

        if grupo not in self._ordem_grupos:
            self._ordem_grupos.append(grupo)

        usados = {l["grupo"] for l in self._linhas}
        self._ordem_grupos = [g for g in self._ordem_grupos if g in usados]
        self._editou = True
        self._atualizar_contagem()

    def _reordenar_natural(self):
        self._linhas.sort(key=lambda l: (
            self._ordem_grupos.index(l["grupo"])
            if l["grupo"] in self._ordem_grupos else 10 ** 6,
            chave_natural(l["rel"])
        ))
        self._editou = True
        self._desenhar_previa()

    # ----- conclusão -----

    def _confirmar(self):
        grupos = agrupar_linhas(self._linhas, self._ordem_grupos)

        if not grupos:
            return

        duplicados = sum(
            1 for l in self._linhas
            if l["selecionado"] and l["estado"] == "duplicado"
        )

        if duplicados and not messagebox.askyesno(
            "Arquivos já cadastrados",
            f"{duplicados} arquivo(s) marcado(s) já constam no catálogo. "
            "Importar mesmo assim?", parent=self
        ):
            return

        nome = os.path.basename(self._raiz.rstrip("/\\")) or self._raiz
        callback = self.ao_importar
        raiz = self._raiz
        self._editou = False
        self.destroy()
        callback(grupos, limpar_rotulo_arquivo(nome), raiz)

    def _fechar(self):
        if self._varrendo:
            self._cancelamento.set()

        if self._editou and any(l["selecionado"] for l in self._linhas):
            resposta = messagebox.askyesnocancel(
                "Descartar importação?",
                "A prévia tem edições não aplicadas.\n\n"
                "Sim = descartar e fechar · Não = continuar editando",
                parent=self
            )

            if not resposta:
                return

        self.destroy()

    def _ao_destruir(self, evento):
        if evento.widget is self:
            self._cancelamento.set()
            cancelar_job(self, self._job)
            cancelar_job(self, self._job_previa)


class JanelaDestinoImportacao(tk.Toplevel):
    """Escolhe: criar item novo ou acrescentar a um item existente."""

    def __init__(self, master, db, nome_sugerido, total, ao_escolher):
        super().__init__(master)
        configurar_tema_escuro(self)
        self.configure(bg=FUNDO_CARD)
        self.title("Destino da importação")
        self.transient(master)
        self.resizable(False, False)
        self.ao_escolher = ao_escolher
        self._itens = sorted(
            [(i[0], i[1]) for i in db.todos()],
            key=lambda x: chave_natural(x[1])
        )
        corpo = ttk.Frame(self, padding=16, style="Escuro.TFrame")
        corpo.pack(fill="both", expand=True)
        ttk.Label(
            corpo, style="EscuroTitulo.TLabel",
            text=f"{total} arquivo(s) prontos para importar"
        ).pack(anchor="w", pady=(0, 8))
        self.var_destino = tk.StringVar(value="novo")
        ttk.Radiobutton(
            corpo, text=f"Criar um item novo («{nome_sugerido}»)",
            value="novo", variable=self.var_destino,
            style="Escuro.TRadiobutton"
        ).pack(anchor="w")
        ttk.Radiobutton(
            corpo, text="Adicionar a um item existente:",
            value="existente", variable=self.var_destino,
            style="Escuro.TRadiobutton"
        ).pack(anchor="w", pady=(6, 0))
        self.var_item = tk.StringVar()
        self.combo = ttk.Combobox(
            corpo, state="readonly", width=48, style="Escuro.TCombobox",
            textvariable=self.var_item,
            values=[f"{nome}  (#{i})" for i, nome in self._itens]
        )
        self.combo.pack(anchor="w", padx=22, pady=4)
        self.combo.bind(
            "<<ComboboxSelected>>", lambda e: self.var_destino.set("existente")
        )
        botoes = ttk.Frame(corpo, style="Escuro.TFrame")
        botoes.pack(fill="x", pady=(12, 0))
        ttk.Button(
            botoes, text="Continuar", style="Destaque.TButton",
            command=self._continuar
        ).pack(side="right")
        ttk.Button(
            botoes, text="Cancelar", style="Escuro.TButton",
            command=self.destroy
        ).pack(side="right", padx=8)
        self.grab_set() if False else None

    def _continuar(self):
        if self.var_destino.get() == "existente":
            idx = self.combo.current()

            if idx < 0:
                messagebox.showwarning(
                    "Destino", "Escolha o item de destino.", parent=self
                )
                return

            destino = self._itens[idx][0]
        else:
            destino = None

        callback = self.ao_escolher
        self.destroy()
        callback(destino)


# ---------- Pesquisa e revisão de metadados ----------

class JanelaRevisaoMetadados(tk.Toplevel):
    """
    Compara o que o formulário tem com o que a fonte trouxe. Nada é
    aplicado sem o usuário marcar o campo; campos já preenchidos vêm
    desmarcados. Ao confirmar chama ao_aplicar({campo: True}, dados).
    """

    def __init__(self, master, atual, dados, ao_aplicar, ao_cancelar=None):
        super().__init__(master)
        configurar_tema_escuro(self)
        self.configure(bg=FUNDO_CARD)
        self.dados, self.ao_aplicar, self.ao_cancelar = (
            dados, ao_aplicar, ao_cancelar
        )
        self.linhas = comparar_metadados(atual, dados)
        self.vars = {}
        self._foto = None
        self._concluido = False
        self.title("Revisar dados encontrados")
        self.geometry(px_geo("860x560"))
        self.minsize(px(560), px(360))
        self.transient(master)
        self.protocol("WM_DELETE_WINDOW", self._cancelar)

        corpo = ttk.Frame(self, padding=14, style="Escuro.TFrame")
        corpo.pack(fill="both", expand=True)
        ttk.Label(
            corpo, style="EscuroTitulo.TLabel",
            text=f"Dados de «{dados.get('titulo', '')}»"
        ).pack(anchor="w")
        ttk.Label(
            corpo, style="EscuroCinza.TLabel", wraplength=px(800),
            text="Marque o que deseja aplicar. Campos que você já preencheu "
                 "vêm desmarcados e só são substituídos se você marcar."
        ).pack(anchor="w", pady=(0, 8))

        if dados.get("erros"):
            ttk.Label(
                corpo, style="EscuroCinza.TLabel", wraplength=px(800),
                text="Avisos da fonte: " + "; ".join(dados["erros"])
            ).pack(anchor="w", pady=(0, 6))

        if not self.linhas:
            ttk.Label(
                corpo, style="Escuro.TLabel", wraplength=px(800),
                text="Nenhuma informação nova: tudo que a fonte trouxe já "
                     "está no formulário (ou ela não trouxe nada). "
                     "Você pode preencher manualmente."
            ).pack(anchor="w", pady=20)
        else:
            area = tk.Canvas(corpo, bg=FUNDO_CARD, highlightthickness=0)
            barra = ttk.Scrollbar(corpo, orient="vertical", command=area.yview)
            area.configure(yscrollcommand=barra.set)
            barra.pack(side="right", fill="y")
            area.pack(side="top", fill="both", expand=True)
            quadro = ttk.Frame(area, style="Escuro.TFrame")
            area.create_window((0, 0), window=quadro, anchor="nw", tags="q")
            area.bind(
                "<Configure>", lambda e: area.itemconfigure("q", width=e.width)
            )
            quadro.bind(
                "<Configure>",
                lambda e: area.configure(scrollregion=area.bbox("all"))
            )
            quadro.columnconfigure(1, weight=1)
            quadro.columnconfigure(2, weight=1)

            for r, linha in enumerate(self.linhas):
                var = tk.BooleanVar(value=linha["padrao"])
                self.vars[linha["campo"]] = var
                ttk.Checkbutton(
                    quadro, text=linha["rotulo"], variable=var,
                    style="Escuro.TCheckbutton"
                ).grid(row=r, column=0, sticky="nw", padx=(0, 10), pady=6)
                ttk.Label(
                    quadro, text="Atual: " + (linha["atual"] or "(vazio)"),
                    style="EscuroCinza.TLabel", wraplength=px(300), justify="left"
                ).grid(row=r, column=1, sticky="nw", padx=4, pady=6)
                ttk.Label(
                    quadro, text="Encontrado: " + linha["novo"],
                    style="Escuro.TLabel", wraplength=px(300), justify="left"
                ).grid(row=r, column=2, sticky="nw", padx=4, pady=6)

            self._mostrar_capa(corpo)

        botoes = ttk.Frame(corpo, style="Escuro.TFrame")
        botoes.pack(fill="x", side="bottom", pady=(8, 0))
        self.btn_aplicar = ttk.Button(
            botoes, text="Aplicar selecionados", style="Destaque.TButton",
            command=self._aplicar,
            state="normal" if self.linhas else "disabled"
        )
        self.btn_aplicar.pack(side="right")
        ttk.Button(
            botoes, text="Não aplicar nada", style="Escuro.TButton",
            command=self._cancelar
        ).pack(side="right", padx=8)

    def _mostrar_capa(self, pai):
        if not (self.dados.get("capa_bytes") and PIL_DISPONIVEL):
            return

        try:
            with Image.open(io.BytesIO(self.dados["capa_bytes"])) as im:
                im = im.convert("RGB")
                im.thumbnail((110, 160))
                self._foto = ImageTk.PhotoImage(im)
            tk.Label(
                pai, image=self._foto, bg=FUNDO_CARD, bd=0
            ).pack(side="left", anchor="sw")
        except Exception:
            self._foto = None

    def _aplicar(self):
        escolhidos = {c: True for c, v in self.vars.items() if v.get()}
        self._concluido = True
        callback, dados = self.ao_aplicar, self.dados
        self.destroy()
        callback(escolhidos, dados)

    def _cancelar(self):
        callback = self.ao_cancelar
        self.destroy()

        if callback and not self._concluido:
            callback()


COR_AVISO_CHAVE_FUNDO = "#1d1606"
COR_AVISO_CHAVE_BORDA = "#6b4a00"
COR_OK_CHAVE = "#46d369"
COR_FALTA_CHAVE = "#f5a623"
ROTULOS_ORIGEM_TMDB = {
    "ambiente": "usando a variável de ambiente TMDB_API_KEY",
    "salva": "chave salva neste PC",
    "embutida": "usando a chave que já vem no programa",
    "": "nenhuma chave neste PC",
}


class PainelChaveTmdb(tk.Frame):
    """
    Campo da chave do TMDB com «Salvar e testar» e «Pegar chave grátis».
    O teste roda em thread; ao_mudar() é chamado depois de salvar/remover.
    extras: lista de (texto, comando) para botões a mais à direita.
    """

    def __init__(self, master, db, ao_mudar=None, fundo=FUNDO_CARD,
                 remover=False, extras=()):
        super().__init__(master, bg=fundo)
        self.db, self.ao_mudar = db, ao_mudar
        self._fila = queue.Queue()
        self.var_chave = tk.StringVar()
        entrada = ttk.Entry(self, textvariable=self.var_chave,
                            style="Escuro.TEntry", font=("Consolas", 10))
        entrada.pack(fill="x", pady=(6, 6))
        entrada.bind("<Return>", lambda e: self._salvar())
        self.entrada = entrada
        botoes = tk.Frame(self, bg=fundo)
        botoes.pack(fill="x")
        self.btn_salvar = ttk.Button(
            botoes, text="Salvar e testar", style="Destaque.TButton",
            command=self._salvar)
        self.btn_salvar.pack(side="left")

        if remover:
            ttk.Button(botoes, text="Remover", style="Escuro.TButton",
                       command=self._remover).pack(side="left", padx=(6, 0))

        for texto, comando in extras:
            ttk.Button(botoes, text=texto, style="Escuro.TButton",
                       command=comando).pack(side="left", padx=(6, 0))

        ttk.Button(botoes, text="Pegar chave grátis ↗", style="Escuro.TButton",
                   command=lambda: webbrowser.open(URL_CHAVE_TMDB)
                   ).pack(side="left", padx=(6, 0))
        self.var_status = tk.StringVar()
        self.lbl_status = tk.Label(self, textvariable=self.var_status,
                                   bg=fundo, anchor="w", justify="left")
        self.lbl_status.pack(fill="x", pady=(6, 0))
        self.mostrar_situacao()

    def mostrar_situacao(self, texto=None, ok=None):
        origem = origem_chave_tmdb(self.db)

        if texto is None:
            texto, ok = ROTULOS_ORIGEM_TMDB[origem], bool(origem)

        self.var_status.set("● " + texto)
        self.lbl_status.configure(fg=COR_OK_CHAVE if ok else COR_FALTA_CHAVE)

    def _salvar(self):
        chave = self.var_chave.get().strip()

        if not chave:
            self._remover()
            return

        self.btn_salvar.configure(state="disabled")
        self.var_status.set("● testando...")
        self.lbl_status.configure(fg=COR_APAGADA)
        threading.Thread(
            target=lambda: self._fila.put(testar_chave_tmdb(chave)),
            daemon=True).start()
        self._esperar(chave)

    def _esperar(self, chave):
        if not widget_existe(self):
            return

        try:
            ok, msg = self._fila.get_nowait()
        except queue.Empty:
            self.after(150, lambda: self._esperar(chave))
            return

        self.btn_salvar.configure(state="normal")

        if not ok:
            self.mostrar_situacao(msg, False)
            return

        self.db.definir_preferencia(PREF_TMDB_CHAVE, chave)
        self.var_chave.set("")
        self.mostrar_situacao("chave salva neste PC e funcionando", True)

        if self.ao_mudar:
            self.ao_mudar()

    def _remover(self):
        self.db.definir_preferencia(PREF_TMDB_CHAVE, "")
        self.var_chave.set("")
        self.mostrar_situacao()

        if self.ao_mudar:
            self.ao_mudar()


class JanelaChaveTmdb(tk.Toplevel):
    """Menu Dados → Chave do TMDB: ver de onde vem a chave e trocar."""

    def __init__(self, master, db):
        super().__init__(master)
        configurar_tema_escuro(self)
        self.configure(bg=FUNDO_CARD)
        self.title("Chave do TMDB")
        self.geometry(px_geo("560x260"))
        self.minsize(px(460), px(230))
        self.transient(master)
        corpo = ttk.Frame(self, padding=14, style="Escuro.TFrame")
        corpo.pack(fill="both", expand=True)
        ttk.Label(corpo, text="🔑 Chave do TMDB",
                  style="EscuroTitulo.TLabel").pack(anchor="w")
        ttk.Label(
            corpo, style="EscuroCinza.TLabel", wraplength=px(520),
            text="Com ela vêm diretor, estúdio e elenco (bom para animes). "
                 "Cole uma vez e fica salva no catálogo deste PC. "
                 "Vazio + Salvar volta para a chave que já vem no programa."
        ).pack(anchor="w")
        self.painel = PainelChaveTmdb(corpo, db, remover=True)
        self.painel.pack(fill="x", pady=(4, 0))
        ttk.Button(corpo, text="Fechar", style="Escuro.TButton",
                   command=self.destroy).pack(anchor="e", side="bottom")
        self.painel.entrada.focus_set()


class JanelaPesquisaMetadados(tk.Toplevel):
    """
    Pesquisa em várias fontes ao mesmo tempo (thread + fila), lista os
    resultados e, ao escolher um, mostra a revisão campo a campo.
    obter_atual() devolve os valores atuais do formulário;
    ao_aplicar(campos, dados) recebe só o que o usuário marcou.
    """

    def __init__(self, master, db, nome, tipo, obter_atual, ao_aplicar):
        super().__init__(master)
        configurar_tema_escuro(self)
        self.configure(bg=FUNDO_CARD)
        self.db, self.obter_atual, self.ao_aplicar = db, obter_atual, ao_aplicar
        self.tipo = tipo
        self._fila = queue.Queue()
        self._cancelamento = threading.Event()
        self._job = None
        self._ocupado = False
        self._candidatos = []
        self.title("Pesquisar metadados")
        self.geometry(px_geo("880x540"))
        self.minsize(px(620), px(400))
        self.transient(master)
        self.bind("<Destroy>", self._ao_destruir, add="+")

        corpo = ttk.Frame(self, padding=14, style="Escuro.TFrame")
        corpo.pack(fill="both", expand=True)
        ttk.Label(
            corpo, text="Pesquisar metadados", style="EscuroTitulo.TLabel"
        ).pack(anchor="w")

        linha = ttk.Frame(corpo, style="Escuro.TFrame")
        linha.pack(fill="x", pady=(8, 0))
        self.var_nome = tk.StringVar(value=nome)
        entrada = ttk.Entry(linha, textvariable=self.var_nome,
                            style="Escuro.TEntry")
        entrada.pack(side="left", fill="x", expand=True, padx=(0, 8))
        entrada.bind("<Return>", lambda e: self._pesquisar())
        self.btn_pesquisar = ttk.Button(
            linha, text="Pesquisar", style="Destaque.TButton",
            command=self._pesquisar
        )
        self.btn_pesquisar.pack(side="left")
        self.btn_cancelar = ttk.Button(
            linha, text="Cancelar", style="Escuro.TButton",
            command=self._cancelar_busca, state="disabled"
        )
        self.btn_cancelar.pack(side="left", padx=6)
        self.progresso = ttk.Progressbar(
            linha, mode="indeterminate", length=100,
            style="Escuro.Horizontal.TProgressbar"
        )
        self.progresso.pack(side="left", padx=6)

        fontes = ttk.Frame(corpo, style="Escuro.TFrame")
        fontes.pack(fill="x", pady=(8, 0))
        ttk.Label(fontes, text="Fontes:", style="Escuro.TLabel").pack(side="left")
        self.vars_fontes = {}

        for chave, rotulo in FONTES_METADADOS:
            var = tk.BooleanVar(value=chave != FONTE_TMDB or bool(
                chaves_de_api(db)))
            self.vars_fontes[chave] = var
            ttk.Checkbutton(
                fontes, text=rotulo, variable=var, style="Escuro.TCheckbutton"
            ).pack(side="left", padx=(10, 0))

        self.aviso_chave = None

        if not chaves_de_api(db) and not db.obter_preferencia(
                PREF_TMDB_AVISO_DISPENSADO, ""):
            self._mostrar_aviso_chave(corpo, antes=fontes)

        self.var_status = tk.StringVar(
            value="Digite o nome e clique em Pesquisar."
        )
        ttk.Label(
            corpo, textvariable=self.var_status, style="Escuro.TLabel",
            wraplength=px(820)
        ).pack(anchor="w", pady=8)

        area = ttk.Frame(corpo, style="Escuro.TFrame")
        area.pack(fill="both", expand=True)
        area.rowconfigure(0, weight=1)
        area.columnconfigure(0, weight=1)
        self.arvore = ttk.Treeview(
            area, columns=("fonte", "titulo", "ano", "descricao"),
            show="headings", style="Escuro.Treeview", selectmode="browse"
        )

        for col, texto, largura in (
            ("fonte", "Fonte", 110), ("titulo", "Título", 260),
            ("ano", "Ano", 60), ("descricao", "Descrição", 380)
        ):
            self.arvore.heading(col, text=texto)
            self.arvore.column(col, width=largura, stretch=col == "descricao")

        self.arvore.grid(row=0, column=0, sticky="nsew")
        vs = ttk.Scrollbar(area, orient="vertical", command=self.arvore.yview)
        vs.grid(row=0, column=1, sticky="ns")
        self.arvore.configure(yscrollcommand=vs.set)
        self.arvore.bind("<Double-Button-1>", lambda e: self._usar())
        self.arvore.bind("<Return>", lambda e: self._usar())

        rodape = ttk.Frame(corpo, style="Escuro.TFrame")
        rodape.pack(fill="x", pady=(8, 0))
        self.btn_usar = ttk.Button(
            rodape, text="Ver dados e escolher o que aplicar",
            style="Destaque.TButton", command=self._usar
        )
        self.btn_usar.pack(side="right")
        ttk.Button(
            rodape, text="Fechar", style="Escuro.TButton",
            command=self.destroy
        ).pack(side="right", padx=8)
        ttk.Label(
            rodape, style="EscuroCinza.TLabel",
            text="Nada é alterado sem a sua confirmação. "
                 "Se nada servir, preencha manualmente."
        ).pack(side="left")
        entrada.focus_set()

    def _mostrar_aviso_chave(self, corpo, antes):
        """Pede a chave uma única vez, quando falta (rodando pelo .py)."""
        caixa = tk.Frame(corpo, bg=COR_AVISO_CHAVE_FUNDO,
                         highlightthickness=1,
                         highlightbackground=COR_AVISO_CHAVE_BORDA,
                         padx=10, pady=8)
        caixa.pack(fill="x", pady=(8, 0), before=antes)
        tk.Label(caixa, text="🔑 Falta a chave do TMDB",
                 bg=COR_AVISO_CHAVE_FUNDO, fg=COR_ULTIMO_ARQUIVO,
                 font=("Segoe UI", 10, "bold"), anchor="w").pack(fill="x")
        tk.Label(
            caixa, bg=COR_AVISO_CHAVE_FUNDO, fg=COR_APAGADA, anchor="w",
            justify="left",
            text="Com ela vêm diretor, estúdio e elenco (bom para animes). "
                 "Só precisa colar uma vez."
        ).pack(fill="x")
        PainelChaveTmdb(
            caixa, self.db, ao_mudar=self._chave_mudou,
            fundo=COR_AVISO_CHAVE_FUNDO,
            extras=(("Agora não", self._dispensar_aviso),)
        ).pack(fill="x")
        self.aviso_chave = caixa

    def _dispensar_aviso(self):
        self.db.definir_preferencia(PREF_TMDB_AVISO_DISPENSADO, "1")

        if self.aviso_chave is not None:
            self.aviso_chave.destroy()
            self.aviso_chave = None

    def _chave_mudou(self):
        tem = bool(chaves_de_api(self.db))
        self.vars_fontes[FONTE_TMDB].set(tem)

        if tem and self.aviso_chave is not None:
            self.after(1500, self._dispensar_aviso)

    def _pesquisar(self):
        nome = self.var_nome.get().strip()
        fontes = [f for f, v in self.vars_fontes.items() if v.get()]

        if self._ocupado:
            return

        if not nome or not fontes:
            messagebox.showwarning(
                "Pesquisa", "Digite um nome e marque ao menos uma fonte.",
                parent=self
            )
            return

        self._cancelamento.clear()
        self._definir_ocupado(True, "Pesquisando em " + ", ".join(
            r.split(" ")[0] for c, r in FONTES_METADADOS if c in fontes
        ) + "...")
        self.arvore.delete(*self.arvore.get_children())
        chaves = chaves_de_api(self.db)

        def tarefa():
            try:
                self._fila.put((
                    "busca", buscar_em_fontes(
                        nome, self.tipo, fontes, chaves, self._cancelamento)
                ))
            except Exception as erro:
                self._fila.put(("falha", mensagem_de_erro(erro)))

        threading.Thread(target=tarefa, daemon=True).start()
        self._agendar()

    def _cancelar_busca(self):
        self._cancelamento.set()
        self.var_status.set("Cancelando...")

    def _agendar(self):
        if self._job is None and widget_existe(self):
            self._job = self.after(80, self._verificar)

    def _verificar(self):
        self._job = None

        if not widget_existe(self):
            return

        try:
            while True:
                tipo_msg, conteudo = self._fila.get_nowait()

                if tipo_msg == "busca":
                    self._mostrar_resultados(*conteudo)
                elif tipo_msg == "detalhe":
                    self._definir_ocupado(False, "")
                    self._abrir_revisao(conteudo)
                elif tipo_msg == "falha":
                    self._definir_ocupado(False, f"Falha: {conteudo}")
        except queue.Empty:
            pass

        if self._ocupado:
            self._agendar()

    def _definir_ocupado(self, ocupado, texto):
        self._ocupado = ocupado
        estado = "disabled" if ocupado else "normal"
        self.btn_pesquisar.configure(state=estado)
        self.btn_usar.configure(state=estado)
        self.btn_cancelar.configure(state="normal" if ocupado else "disabled")

        if ocupado:
            self.progresso.start(12)
        else:
            self.progresso.stop()

        if texto:
            self.var_status.set(texto)

    def _mostrar_resultados(self, candidatos, erros):
        self._candidatos = candidatos

        for i, c in enumerate(candidatos):
            rotulo = dict(FONTES_METADADOS).get(c["fonte"], c["fonte"])
            self.arvore.insert("", "end", iid=str(i), values=(
                rotulo.split(" ")[0], c["titulo"], c.get("ano") or "",
                c.get("descricao") or ""
            ))

        partes = [f"{len(candidatos)} resultado(s)."]

        for fonte, msg in erros.items():
            partes.append(f"⚠ {dict(FONTES_METADADOS)[fonte].split(' ')[0]}: {msg}")

        if not candidatos:
            partes.append("Nada encontrado — ajuste o nome ou preencha manualmente.")
        else:
            self.arvore.selection_set("0")

        self._definir_ocupado(False, " ".join(partes))

    def _usar(self):
        selecao = self.arvore.selection()

        if self._ocupado or not selecao:
            return

        candidato = self._candidatos[int(selecao[0])]
        self._cancelamento.clear()
        self._definir_ocupado(True, f"Buscando dados de «{candidato['titulo']}»...")
        chaves = chaves_de_api(self.db)

        def tarefa():
            try:
                self._fila.put(("detalhe", detalhar_candidato(
                    candidato, self.tipo, chaves)))
            except Exception as erro:
                self._fila.put(("falha", mensagem_de_erro(erro)))

        threading.Thread(target=tarefa, daemon=True).start()
        self._agendar()

    def _abrir_revisao(self, dados):
        JanelaRevisaoMetadados(
            self, self.obter_atual(), dados,
            lambda campos, d: (self.ao_aplicar(campos, d), self.destroy())
        )

    def _ao_destruir(self, evento):
        if evento.widget is self:
            self._cancelamento.set()
            cancelar_job(self, self._job)


class JanelaEdicaoLote(tk.Toplevel):
    """
    Edição em lote dos itens selecionados, com prévia ANTES/DEPOIS.
    Tudo é gravado numa única transação do SQLite (tudo ou nada).
    """

    MODOS_TAGS = (
        ("nao", "Não alterar"), ("acrescentar", "Acrescentar"),
        ("substituir", "Substituir tudo"), ("remover", "Remover"),
    )

    def __init__(self, master, db, ids, ao_concluir):
        super().__init__(master)
        configurar_tema_escuro(self)
        self.configure(bg=FUNDO_CARD)
        self.db, self.ids, self.ao_concluir = db, list(ids), ao_concluir
        self._capa_nova = None
        self._mudancas = []
        self.title(f"Editar {len(self.ids)} item(ns) em lote")
        self.geometry(px_geo("820x640"))
        self.minsize(px(640), px(480))
        self.transient(master)

        corpo = ttk.Frame(self, padding=14, style="Escuro.TFrame")
        corpo.pack(fill="both", expand=True)
        ttk.Label(
            corpo, style="EscuroTitulo.TLabel",
            text=f"Editar {len(self.ids)} item(ns) em lote"
        ).pack(anchor="w")
        ttk.Label(
            corpo, style="EscuroCinza.TLabel", wraplength=px(760),
            text="Escolha o que mudar. «Não alterar» mantém o campo como está. "
                 "Veja a prévia antes de aplicar; nada é gravado até lá."
        ).pack(anchor="w", pady=(0, 8))

        grade = ttk.Frame(corpo, style="Escuro.TFrame")
        grade.pack(fill="x")
        grade.columnconfigure(2, weight=1)
        self.vars_modo, self.vars_texto = {}, {}

        for r, (campo, rotulo) in enumerate((
            ("generos", "Gêneros"), ("palavras_chave", "Palavras-chave"),
            ("participantes", "Participantes"),
        )):
            ttk.Label(grade, text=rotulo, style="Escuro.TLabel").grid(
                row=r, column=0, sticky="w", pady=4)
            modo = tk.StringVar(value=self.MODOS_TAGS[0][1])
            ttk.Combobox(
                grade, state="readonly", width=16, textvariable=modo,
                style="Escuro.TCombobox",
                values=[m for _, m in self.MODOS_TAGS]
            ).grid(row=r, column=1, padx=8)
            texto = tk.StringVar()
            ttk.Entry(grade, textvariable=texto, style="Escuro.TEntry").grid(
                row=r, column=2, sticky="ew")
            self.vars_modo[campo], self.vars_texto[campo] = modo, texto

        r = 3
        ttk.Label(grade, text="O que é? (linha)", style="Escuro.TLabel").grid(
            row=r, column=0, sticky="w", pady=4)
        self.var_class_modo = tk.StringVar(value="Não alterar")
        ttk.Combobox(
            grade, state="readonly", width=16, style="Escuro.TCombobox",
            textvariable=self.var_class_modo,
            values=["Não alterar", "Definir", "Limpar"]
        ).grid(row=r, column=1, padx=8)
        self.var_class = tk.StringVar()
        ttk.Combobox(
            grade, textvariable=self.var_class, style="Escuro.TCombobox",
            values=sorted(set(db.classificacoes_por_id().values()) - {""})
        ).grid(row=r, column=2, sticky="ew")

        r = 4
        ttk.Label(grade, text="Capa", style="Escuro.TLabel").grid(
            row=r, column=0, sticky="w", pady=4)
        self.var_capa_modo = tk.StringVar(value="Não alterar")
        ttk.Combobox(
            grade, state="readonly", width=16, style="Escuro.TCombobox",
            textvariable=self.var_capa_modo,
            values=["Não alterar", "Definir imagem", "Remover capa"]
        ).grid(row=r, column=1, padx=8)
        linha_capa = ttk.Frame(grade, style="Escuro.TFrame")
        linha_capa.grid(row=r, column=2, sticky="ew")
        self.var_capa_nome = tk.StringVar(value="(nenhuma imagem escolhida)")
        ttk.Button(
            linha_capa, text="Escolher imagem...", style="Escuro.TButton",
            command=self._escolher_capa
        ).pack(side="left")
        ttk.Label(
            linha_capa, textvariable=self.var_capa_nome,
            style="EscuroCinza.TLabel"
        ).pack(side="left", padx=8)

        barra = ttk.Frame(corpo, style="Escuro.TFrame")
        barra.pack(fill="x", pady=8)
        ttk.Button(
            barra, text="Ver prévia", style="Escuro.TButton",
            command=self._prever
        ).pack(side="left")
        self.var_resumo = tk.StringVar(value="")
        ttk.Label(
            barra, textvariable=self.var_resumo, style="Escuro.TLabel"
        ).pack(side="left", padx=10)

        area = ttk.Frame(corpo, style="Escuro.TFrame")
        area.pack(fill="both", expand=True)
        area.rowconfigure(0, weight=1)
        area.columnconfigure(0, weight=1)
        self.arvore = ttk.Treeview(
            area, columns=("item", "campo", "antes", "depois"),
            show="headings", style="Escuro.Treeview"
        )

        for col, texto, largura in (
            ("item", "Item", 190), ("campo", "Campo", 110),
            ("antes", "Antes", 230), ("depois", "Depois", 230)
        ):
            self.arvore.heading(col, text=texto)
            self.arvore.column(col, width=largura)

        self.arvore.grid(row=0, column=0, sticky="nsew")
        vs = ttk.Scrollbar(area, orient="vertical", command=self.arvore.yview)
        vs.grid(row=0, column=1, sticky="ns")
        self.arvore.configure(yscrollcommand=vs.set)

        rodape = ttk.Frame(corpo, style="Escuro.TFrame")
        rodape.pack(fill="x", pady=(8, 0))
        self.btn_aplicar = ttk.Button(
            rodape, text="Aplicar a todos", style="Destaque.TButton",
            command=self._aplicar, state="disabled"
        )
        self.btn_aplicar.pack(side="right")
        ttk.Button(
            rodape, text="Cancelar", style="Escuro.TButton",
            command=self._cancelar
        ).pack(side="right", padx=8)
        self.protocol("WM_DELETE_WINDOW", self._cancelar)

    def _escolher_capa(self):
        caminho = filedialog.askopenfilename(
            parent=self, title="Selecione a imagem de capa",
            filetypes=[("Imagens", "*.jpg *.jpeg *.png *.gif *.bmp *.webp")]
        )

        if caminho:
            self.definir_capa_origem(caminho)

    def definir_capa_origem(self, caminho):
        try:
            with open(caminho, "rb") as arquivo:
                conteudo = arquivo.read(MAX_BYTES_CAPA * 3 + 1)

            if len(conteudo) > MAX_BYTES_CAPA * 3:
                raise ValueError("Imagem grande demais (máx. 24 MB).")

            processar_capa(conteudo, MODO_CAPA_ORIGINAL)
        except (OSError, ValueError) as erro:
            messagebox.showerror("Imagem inválida", str(erro), parent=self)
            return False

        self._capa_nova = caminho
        self.var_capa_nome.set(os.path.basename(caminho))
        self.var_capa_modo.set("Definir imagem")
        return True

    def _modo(self, campo):
        rotulo = self.vars_modo[campo].get()

        for chave, texto in self.MODOS_TAGS:
            if texto == rotulo:
                return chave

        return "nao"

    def operacoes(self, caminho_capa=None):
        """Operações marcadas -> dict para BancoCatalogo.aplicar_edicao_lote."""
        ops = {}

        for campo in ("generos", "palavras_chave", "participantes"):
            modo = self._modo(campo)
            valores = partes_tags(self.vars_texto[campo].get())

            if modo != "nao" and (valores or modo == "substituir"):
                ops[campo] = (modo, valores)

        modo = self.var_class_modo.get()

        if modo == "Definir" and self.var_class.get().strip():
            ops["classificacao"] = ("definir", self.var_class.get().strip())
        elif modo == "Limpar":
            ops["classificacao"] = ("limpar", None)

        modo = self.var_capa_modo.get()

        if modo == "Remover capa":
            ops["capa"] = ("remover", None)
        elif modo == "Definir imagem" and self._capa_nova:
            ops["capa"] = ("definir", caminho_capa or self._capa_nova)

        return ops

    def _prever(self):
        ops = self.operacoes()
        self.arvore.delete(*self.arvore.get_children())
        self.btn_aplicar.configure(state="disabled")

        if not ops:
            self.var_resumo.set("Nada a alterar: escolha ao menos uma operação.")
            return False

        self._mudancas = self.db.prever_edicao_lote(self.ids, ops)
        afetados = len({m[0] for m in self._mudancas})

        for n, (item_id, nome, campo, antes, depois) in enumerate(
            self._mudancas
        ):
            if campo == "capa":
                antes = os.path.basename(antes) if antes else ""
                depois = os.path.basename(depois) if depois else "(removida)"

            self.arvore.insert("", "end", iid=str(n), values=(
                nome, campo, antes or "(vazio)", depois or "(vazio)"))

        self.var_resumo.set(
            f"{afetados} de {len(self.ids)} item(ns) serão alterados."
            if afetados else "Nenhum item muda com estas operações."
        )

        if afetados:
            self.btn_aplicar.configure(state="normal")

        return bool(afetados)

    def _aplicar(self):
        if not self._prever():
            return

        afetados = len({m[0] for m in self._mudancas})

        if not messagebox.askyesno(
            "Confirmar edição em lote",
            f"Aplicar as alterações a {afetados} item(ns)?\\n"
            "Um backup automático é feito antes.", parent=self
        ):
            return

        ops = self.operacoes()
        nova_capa = None

        try:
            try:
                GerenciadorBackup(self.db).criar_backup("antes-do-lote")
            except ErroBackup as erro:
                if not messagebox.askyesno(
                    "Backup não criado",
                    f"{erro}\\n\\nContinuar mesmo assim?", parent=self
                ):
                    return

            if "capa" in ops and ops["capa"][0] == "definir":
                nova_capa = importar_capa_arquivo(
                    self._capa_nova, "lote", MODO_CAPA_PREENCHER)
                ops["capa"] = ("definir", nova_capa)

            resultado = self.db.aplicar_edicao_lote(self.ids, ops)
        except (sqlite3.Error, ValueError, ErroBackup, OSError) as erro:
            if nova_capa:
                descartar_capa_orfa(self.db, nova_capa)

            messagebox.showerror(
                "Edição em lote",
                f"Nada foi alterado.\\n\\n{erro}", parent=self
            )
            return

        for antiga in set(resultado["capas_antigas"]):
            descartar_capa_orfa(self.db, antiga)

        callback = self.ao_concluir
        self.destroy()
        callback(resultado)

    def _cancelar(self):
        self.destroy()


# ---------- Organização de arquivos de um item ----------

def aplicar_regra_rotulo(rotulo, caminho, regra, indice):
    """
    Novo rótulo (sem tocar no arquivo em disco). regra = (tipo, a, b):
      ("substituir", localizar, trocar) · ("prefixo", texto, None)
      ("sufixo", texto, None) · ("numerar", "Episódio {n:02d}", inicio)
      ("sugerir", None, None)  -> a partir do nome do arquivo
    """
    tipo, a, b = regra

    if tipo == "substituir":
        novo = rotulo.replace(a, b or "") if a else rotulo
    elif tipo == "prefixo":
        novo = (a or "") + rotulo
    elif tipo == "sufixo":
        novo = rotulo + (a or "")
    elif tipo == "numerar":
        inicio = int(b) if b not in (None, "") else 1
        novo = (a or "{n}").replace("{n}", str(inicio + indice)) \
            if "{n:" not in (a or "") else (a or "").format(n=inicio + indice)
    elif tipo == "sugerir":
        novo = rotulo_sugerido(os.path.basename(caminho))
    else:
        raise ValueError(f"Regra desconhecida: {tipo}")

    return limpar_rotulo_arquivo(novo) or rotulo


class JanelaOrganizarArquivos(tk.Toplevel):
    """
    Gerencia grupos e arquivos de um item já cadastrado: renomear rótulos
    em lote, reordenar (manual ou natural), mover entre grupos, criar e
    renomear grupos e remover do CATÁLOGO (o arquivo em disco nunca é
    tocado). Nada é gravado até «Salvar»; fechar com alterações pergunta.
    """

    def __init__(self, master, db, item_id, ao_concluir):
        super().__init__(master)
        configurar_tema_escuro(self)
        self.configure(bg=FUNDO_CARD)
        self.db, self.item_id, self.ao_concluir = db, item_id, ao_concluir
        card = db.obter_card(item_id)
        self.nome_item = card[1]
        self.grupos = [[n, list(a)] for n, a in decodificar_grupos(card[2])]
        self._original = codificar_grupos(self.grupos)
        self._pilha_desfazer = []
        self.title(f"Organizar arquivos — {self.nome_item}")
        self.geometry(px_geo("980x640"))
        self.minsize(px(700), px(460))
        self.transient(master)
        self.protocol("WM_DELETE_WINDOW", self._tentar_fechar)

        corpo = ttk.Frame(self, padding=12, style="Escuro.TFrame")
        corpo.pack(fill="both", expand=True)
        ttk.Label(
            corpo, style="EscuroTitulo.TLabel",
            text=f"Organizar arquivos — {self.nome_item}"
        ).pack(anchor="w")
        ttk.Label(
            corpo, style="EscuroCinza.TLabel", wraplength=px(920),
            text="Só o catálogo muda: os arquivos no disco nunca são movidos, "
                 "renomeados ou apagados. Selecione várias linhas com Ctrl/Shift."
        ).pack(anchor="w", pady=(0, 6))

        area = ttk.Frame(corpo, style="Escuro.TFrame")
        area.pack(fill="both", expand=True)
        area.rowconfigure(0, weight=1)
        area.columnconfigure(0, weight=1)
        self.arvore = ttk.Treeview(
            area, columns=("caminho",), style="Escuro.Treeview",
            selectmode="extended"
        )
        self.arvore.heading("#0", text="Grupo / rótulo")
        self.arvore.heading("caminho", text="Caminho")
        self.arvore.column("#0", width=px(380))
        self.arvore.column("caminho", width=px(520))
        self.arvore.grid(row=0, column=0, sticky="nsew")
        vs = ttk.Scrollbar(area, orient="vertical", command=self.arvore.yview)
        vs.grid(row=0, column=1, sticky="ns")
        hs = ttk.Scrollbar(area, orient="horizontal", command=self.arvore.xview)
        hs.grid(row=1, column=0, sticky="ew")
        self.arvore.configure(yscrollcommand=vs.set, xscrollcommand=hs.set)
        instalar_roda_local(self)

        self.var_status = tk.StringVar(value="")
        ttk.Label(
            corpo, textvariable=self.var_status, style="EscuroCinza.TLabel"
        ).pack(anchor="w", pady=(4, 0))

        for linha_botoes in (
            (("Renomear rótulos...", self._renomear_lote),
             ("Editar rótulo...", self._editar_rotulo),
             ("▲ Subir", lambda: self._mover(-1)),
             ("▼ Descer", lambda: self._mover(1)),
             ("Ordem natural", self._ordenar_natural)),
            (("Mover para grupo...", self._mover_para_grupo),
             ("Novo grupo...", self._novo_grupo),
             ("Renomear grupo...", self._renomear_grupo),
             ("Remover do catálogo", self._remover),
             ("Adicionar arquivos...", self._adicionar_arquivos),
             ("Adicionar pasta...", self._adicionar_pasta)),
        ):
            fila = ttk.Frame(corpo, style="Escuro.TFrame")
            fila.pack(fill="x", pady=(6, 0))

            for texto, comando in linha_botoes:
                ttk.Button(
                    fila, text=texto, style="Escuro.TButton", command=comando
                ).pack(side="left", padx=(0, 6))

        rodape = ttk.Frame(corpo, style="Escuro.TFrame")
        rodape.pack(fill="x", pady=(10, 0))
        self.btn_salvar = ttk.Button(
            rodape, text="Salvar", style="Destaque.TButton",
            command=self._salvar
        )
        self.btn_salvar.pack(side="right")
        ttk.Button(
            rodape, text="Cancelar", style="Escuro.TButton",
            command=self._tentar_fechar
        ).pack(side="right", padx=8)
        self.btn_desfazer = ttk.Button(
            rodape, text="↶ Desfazer", style="Escuro.TButton",
            command=self._desfazer, state="disabled"
        )
        self.btn_desfazer.pack(side="left")
        self._desenhar()

    # ----- estado -----

    def tem_alteracoes(self):
        return codificar_grupos(self.grupos) != self._original

    def _guardar_estado(self):
        self._pilha_desfazer.append([[n, list(a)] for n, a in self.grupos])
        del self._pilha_desfazer[:-50]
        self.btn_desfazer.configure(state="normal")

    def _desfazer(self):
        if self._pilha_desfazer:
            self.grupos = self._pilha_desfazer.pop()
            self._desenhar()

        if not self._pilha_desfazer:
            self.btn_desfazer.configure(state="disabled")

    def _desenhar(self, selecionar=()):
        abertos = {
            i for i in self.arvore.get_children()
            if self.arvore.item(i, "open")
        }
        primeira = not self.arvore.get_children()
        self.arvore.delete(*self.arvore.get_children())
        total = 0

        for gi, (nome, arquivos) in enumerate(self.grupos):
            self.arvore.insert(
                "", "end", iid=f"g{gi}", open=primeira or f"g{gi}" in abertos,
                text=f"📁 {nome or SEM_PASTA_LABEL}  ({len(arquivos)})",
                values=("",)
            )

            for fi, (rotulo, caminho) in enumerate(arquivos):
                self.arvore.insert(
                    f"g{gi}", "end", iid=f"g{gi}f{fi}", text=rotulo,
                    values=(caminho,)
                )

            total += len(arquivos)

        for iid in selecionar:
            if self.arvore.exists(iid):
                self.arvore.selection_add(iid)

        self.var_status.set(
            f"{len(self.grupos)} grupo(s) · {total} arquivo(s)"
            + ("  — alterações não salvas" if self.tem_alteracoes() else ""))

    def _selecao(self):
        """([(gi, fi)] arquivos, [gi] grupos inteiros selecionados)."""
        arquivos, grupos = [], []

        for iid in self.arvore.selection():
            if "f" in iid:
                g, f = iid[1:].split("f")
                arquivos.append((int(g), int(f)))
            else:
                grupos.append(int(iid[1:]))

        return sorted(arquivos), sorted(grupos)

    def _arquivos_alvo(self):
        """Arquivos selecionados + todos os de grupos selecionados."""
        arquivos, grupos = self._selecao()
        alvo = set(arquivos)

        for gi in grupos:
            alvo.update((gi, fi) for fi in range(len(self.grupos[gi][1])))

        return sorted(alvo)

    def _exigir_selecao(self):
        alvo = self._arquivos_alvo()

        if not alvo:
            messagebox.showinfo(
                "Organizar", "Selecione arquivos ou grupos primeiro.",
                parent=self)

        return alvo

    # ----- operações -----

    def renomear_rotulos(self, alvo, regra):
        self._guardar_estado()

        for n, (gi, fi) in enumerate(alvo):
            rotulo, caminho = self.grupos[gi][1][fi]
            self.grupos[gi][1][fi] = (
                aplicar_regra_rotulo(rotulo, caminho, regra, n), caminho)

        self._desenhar([f"g{g}f{f}" for g, f in alvo])

    def _renomear_lote(self):
        alvo = self._exigir_selecao()

        if not alvo:
            return

        dlg = JanelaRegraRotulos(self, alvo and [
            self.grupos[g][1][f][0] for g, f in alvo][:5])
        self.wait_window(dlg)

        if dlg.regra:
            try:
                self.renomear_rotulos(alvo, dlg.regra)
            except (ValueError, KeyError, IndexError) as erro:
                messagebox.showerror(
                    "Regra inválida", f"Não foi possível aplicar: {erro}",
                    parent=self)

    def _editar_rotulo(self):
        arquivos, _ = self._selecao()

        if len(arquivos) != 1:
            messagebox.showinfo(
                "Editar rótulo", "Selecione um único arquivo.", parent=self)
            return

        gi, fi = arquivos[0]
        atual = self.grupos[gi][1][fi]
        novo = pedir_texto(self, "Editar rótulo", "Rótulo:", atual[0])
        novo = limpar_rotulo_arquivo(novo or "")

        if novo:
            self._guardar_estado()
            self.grupos[gi][1][fi] = (novo, atual[1])
            self._desenhar([f"g{gi}f{fi}"])

    def _mover(self, direcao):
        arquivos, _ = self._selecao()

        if not arquivos:
            return

        por_grupo = {}

        for gi, fi in arquivos:
            por_grupo.setdefault(gi, []).append(fi)

        self._guardar_estado()
        novos = []

        for gi, indices in por_grupo.items():
            lista = self.grupos[gi][1]
            ordem = indices if direcao < 0 else indices[::-1]

            for fi in ordem:
                alvo = fi + direcao

                if 0 <= alvo < len(lista) and alvo not in indices:
                    lista[fi], lista[alvo] = lista[alvo], lista[fi]
                    indices[indices.index(fi)] = alvo

            novos += [f"g{gi}f{fi}" for fi in indices]

        self._desenhar(novos)

    def _ordenar_natural(self):
        arquivos, grupos = self._selecao()
        alvo_grupos = set(grupos) | {g for g, _ in arquivos} \
            or set(range(len(self.grupos)))
        self._guardar_estado()

        for gi in alvo_grupos:
            self.grupos[gi][1].sort(key=lambda a: chave_natural(a[0]))

        self._desenhar()

    def _indice_grupo(self, nome, criar=True):
        nome = limpar_rotulo_arquivo(nome) or None

        for i, (n, _) in enumerate(self.grupos):
            if (n is None and nome is None) or (
                n is not None and nome is not None
                and normalizar_texto(n) == normalizar_texto(nome)
            ):
                return i

        if not criar:
            return None

        self.grupos.append([nome, []])
        return len(self.grupos) - 1

    def mover_para_grupo(self, alvo, nome_grupo):
        self._guardar_estado()
        destino = self._indice_grupo(nome_grupo)
        movidos = [self.grupos[g][1][f] for g, f in alvo]

        for g, f in sorted(alvo, reverse=True):
            if g != destino:
                del self.grupos[g][1][f]
            else:
                movidos = [m for m in movidos]

        # Arquivos que já estavam no destino permanecem; os outros entram.
        existentes = {c for _, c in self.grupos[destino][1]}

        for rotulo, caminho in movidos:
            if caminho not in existentes:
                self.grupos[destino][1].append((rotulo, caminho))
                existentes.add(caminho)

        self._desenhar()

    def _mover_para_grupo(self):
        alvo = self._exigir_selecao()

        if not alvo:
            return

        nomes = ", ".join(n for n, _ in self.grupos if n)[:200]
        nome = pedir_texto(
            self, "Mover para grupo",
            "Grupo de destino (novo ou existente"
            + (f": {nomes}" if nomes else "") + "):", "")

        if nome is not None:
            self.mover_para_grupo(alvo, nome)

    def _novo_grupo(self):
        nome = pedir_texto(self, "Novo grupo", "Nome do grupo:", "")

        if nome and limpar_rotulo_arquivo(nome):
            if self._indice_grupo(nome, criar=False) is not None:
                messagebox.showinfo(
                    "Novo grupo", "Já existe um grupo com esse nome.",
                    parent=self)
                return

            self._guardar_estado()
            self._indice_grupo(nome)
            self._desenhar()

    def _renomear_grupo(self):
        _, grupos = self._selecao()
        arquivos, _ = self._selecao()
        gi = grupos[0] if grupos else (arquivos[0][0] if arquivos else None)

        if gi is None:
            messagebox.showinfo(
                "Renomear grupo", "Selecione um grupo.", parent=self)
            return

        novo = pedir_texto(
            self, "Renomear grupo", "Novo nome:", self.grupos[gi][0] or "")

        if novo is None:
            return

        novo = limpar_rotulo_arquivo(novo) or None
        existente = self._indice_grupo(novo, criar=False)

        if existente is not None and existente != gi:
            messagebox.showinfo(
                "Renomear grupo",
                "Já existe um grupo com esse nome. Use «Mover para grupo» "
                "para juntar.", parent=self)
            return

        self._guardar_estado()
        self.grupos[gi][0] = novo
        self._desenhar()

    def _remover(self):
        arquivos, grupos = self._selecao()
        alvo = self._arquivos_alvo()

        if not alvo:
            return

        if not messagebox.askyesno(
            "Remover do catálogo",
            f"Remover {len(alvo)} arquivo(s) do catálogo"
            + (f" e {len(grupos)} grupo(s)" if grupos else "")
            + "?\nOs arquivos NÃO são apagados do disco.", parent=self
        ):
            return

        self._guardar_estado()

        for g, f in sorted(alvo, reverse=True):
            del self.grupos[g][1][f]

        for gi in sorted(grupos, reverse=True):
            if not self.grupos[gi][1]:
                del self.grupos[gi]

        self._desenhar()

    def _adicionar_arquivos(self):
        caminhos = filedialog.askopenfilenames(parent=self, title="Adicionar arquivos")

        if not caminhos:
            return

        arquivos, grupos = self._selecao()
        gi = grupos[0] if grupos else (arquivos[0][0] if arquivos else 0)
        self.adicionar_arquivos(gi, caminhos)

    def adicionar_arquivos(self, gi, caminhos):
        self._guardar_estado()
        novos = [(rotulo_sugerido(os.path.basename(c)), c) for c in caminhos]
        self.grupos, adic, ign = mesclar_grupos(
            self.grupos, [[self.grupos[gi][0], novos]])
        self._desenhar()
        return adic, ign

    def _adicionar_pasta(self):
        def receber(grupos, nome, raiz):
            self._guardar_estado()
            self.grupos, adic, ign = mesclar_grupos(self.grupos, grupos)
            self._desenhar()
            messagebox.showinfo(
                "Adicionar pasta",
                f"{adic} arquivo(s) adicionados"
                + (f"; {len(ign)} já existiam." if ign else "."), parent=self)

        JanelaImportarPasta(
            self, self.db, receber, grupos_atuais=self.grupos,
            texto_botao="Adicionar ao item")

    # ----- saída -----

    def _salvar(self):
        if not any(a for _, a in self.grupos):
            messagebox.showwarning(
                "Organizar", "O item precisa ter ao menos um arquivo.",
                parent=self)
            return

        grupos = [g for g in self.grupos if g[1] or g[0] is not None]

        try:
            self.db.atualizar_arquivos(self.item_id, codificar_grupos(grupos))
        except sqlite3.Error as erro:
            messagebox.showerror("Erro ao salvar", str(erro), parent=self)
            return

        self._original = codificar_grupos(self.grupos)
        callback = self.ao_concluir
        self.destroy()
        callback()

    def _tentar_fechar(self):
        if self.tem_alteracoes():
            resposta = messagebox.askyesnocancel(
                "Alterações não salvas",
                "Há alterações não salvas.\n\n"
                "Sim = Salvar · Não = Descartar · Cancelar = Continuar editando",
                parent=self)

            if resposta is None:
                return

            if resposta:
                self._salvar()
                return

        self.destroy()


class JanelaRegraRotulos(tk.Toplevel):
    """Escolhe a regra de renomeação de rótulos (com prévia dos 5 primeiros)."""

    def __init__(self, master, exemplos):
        super().__init__(master)
        configurar_tema_escuro(self)
        self.configure(bg=FUNDO_CARD)
        self.regra = None
        self.exemplos = exemplos
        self.title("Renomear rótulos")
        self.transient(master)
        corpo = ttk.Frame(self, padding=14, style="Escuro.TFrame")
        corpo.pack(fill="both", expand=True)
        self.var_tipo = tk.StringVar(value="numerar")
        self.var_a, self.var_b = tk.StringVar(), tk.StringVar()

        opcoes = (
            ("numerar", "Numerar  (texto com {n} ou {n:02d}; início no 2º campo)"),
            ("substituir", "Substituir  (localizar → trocar por)"),
            ("prefixo", "Acrescentar prefixo"),
            ("sufixo", "Acrescentar sufixo"),
            ("sugerir", "Sugerir a partir do nome do arquivo"),
        )

        for valor, texto in opcoes:
            ttk.Radiobutton(
                corpo, text=texto, value=valor, variable=self.var_tipo,
                style="Escuro.TRadiobutton", command=self._atualizar
            ).pack(anchor="w")

        linha = ttk.Frame(corpo, style="Escuro.TFrame")
        linha.pack(fill="x", pady=8)
        self.entry_a = ttk.Entry(linha, textvariable=self.var_a, width=34,
                                 style="Escuro.TEntry")
        self.entry_a.pack(side="left", padx=(0, 6))
        self.entry_b = ttk.Entry(linha, textvariable=self.var_b, width=16,
                                 style="Escuro.TEntry")
        self.entry_b.pack(side="left")
        self.var_a.set("Episódio {n:02d}")
        self.var_b.set("1")
        self.var_a.trace_add("write", lambda *_: self._atualizar())
        self.var_b.trace_add("write", lambda *_: self._atualizar())
        self.var_previa = tk.StringVar()
        ttk.Label(corpo, textvariable=self.var_previa, style="EscuroCinza.TLabel",
                  wraplength=px(460), justify="left").pack(anchor="w")
        botoes = ttk.Frame(corpo, style="Escuro.TFrame")
        botoes.pack(fill="x", pady=(10, 0))
        ttk.Button(botoes, text="Aplicar", style="Destaque.TButton",
                   command=self._ok).pack(side="right")
        ttk.Button(botoes, text="Cancelar", style="Escuro.TButton",
                   command=self.destroy).pack(side="right", padx=8)
        self._atualizar()

    def _regra(self):
        return (self.var_tipo.get(), self.var_a.get(), self.var_b.get())

    def _atualizar(self):
        try:
            linhas = [
                aplicar_regra_rotulo(r, r, self._regra(), i)
                for i, r in enumerate(self.exemplos)
            ]
            self.var_previa.set("Prévia:\n" + "\n".join(
                f"  {a}  →  {b}" for a, b in zip(self.exemplos, linhas)))
        except (ValueError, KeyError, IndexError) as erro:
            self.var_previa.set(f"Regra inválida: {erro}")

    def _ok(self):
        try:
            aplicar_regra_rotulo("x", "x", self._regra(), 0)
        except (ValueError, KeyError, IndexError):
            return

        self.regra = self._regra()
        self.destroy()


class DialogoEscolha(tk.Toplevel):
    """Diálogo modal escuro com botões livres; .resultado = chave escolhida."""

    def __init__(self, master, titulo, texto, opcoes, padrao=None):
        super().__init__(master)
        configurar_tema_escuro(self)
        self.configure(bg=FUNDO_CARD)
        self.title(titulo)
        self.transient(master)
        self.resizable(False, False)
        self.resultado = None
        corpo = ttk.Frame(self, padding=16, style="Escuro.TFrame")
        corpo.pack(fill="both", expand=True)
        ttk.Label(
            corpo, text=texto, style="Escuro.TLabel", wraplength=px(460),
            justify="left"
        ).pack(anchor="w", pady=(0, 12))
        botoes = ttk.Frame(corpo, style="Escuro.TFrame")
        botoes.pack(fill="x")

        for chave, rotulo in reversed(opcoes):
            ttk.Button(
                botoes, text=rotulo,
                style="Destaque.TButton" if chave == padrao else "Escuro.TButton",
                command=lambda c=chave: self._escolher(c)
            ).pack(side="right", padx=(6, 0))

        self.protocol("WM_DELETE_WINDOW", lambda: self._escolher(None))
        self.bind("<Escape>", lambda e: self._escolher(None))
        self.update_idletasks()
        self.grab_set() if self.winfo_viewable() else None

    def _escolher(self, chave):
        self.resultado = chave
        self.destroy()

    @classmethod
    def perguntar(cls, master, titulo, texto, opcoes, padrao=None):
        janela = cls(master, titulo, texto, opcoes, padrao)
        master.wait_window(janela)
        return janela.resultado


class JanelaLixeira(tk.Toplevel):
    """Itens removidos do catálogo (os arquivos em disco nunca foram tocados)."""

    def __init__(self, master, db, ao_restaurar):
        super().__init__(master)
        configurar_tema_escuro(self)
        self.configure(bg=FUNDO_CARD)
        self.db, self.ao_restaurar = db, ao_restaurar
        self.title("Lixeira")
        self.geometry(px_geo("620x420"))
        self.transient(master)
        corpo = ttk.Frame(self, padding=14, style="Escuro.TFrame")
        corpo.pack(fill="both", expand=True)
        ttk.Label(corpo, text="Lixeira", style="EscuroTitulo.TLabel").pack(anchor="w")
        ttk.Label(
            corpo, style="EscuroCinza.TLabel", wraplength=px(560),
            text=f"Itens removidos ficam aqui por {LIXEIRA_DIAS_PADRAO} dias "
                 "e podem ser restaurados (com favorito e coleções)."
        ).pack(anchor="w", pady=(0, 8))
        self.arvore = ttk.Treeview(
            corpo, columns=("nome", "quando"), show="headings",
            style="Escuro.Treeview", selectmode="browse")
        self.arvore.heading("nome", text="Item")
        self.arvore.heading("quando", text="Removido em")
        self.arvore.column("nome", width=px(360))
        self.arvore.column("quando", width=px(170))
        self.arvore.pack(fill="both", expand=True)
        botoes = ttk.Frame(corpo, style="Escuro.TFrame")
        botoes.pack(fill="x", pady=(8, 0))
        ttk.Button(botoes, text="Restaurar", style="Destaque.TButton",
                   command=self._restaurar).pack(side="left")
        ttk.Button(botoes, text="Apagar definitivamente",
                   style="Escuro.TButton", command=self._descartar
                   ).pack(side="left", padx=8)
        ttk.Button(botoes, text="Fechar", style="Escuro.TButton",
                   command=self.destroy).pack(side="right")
        self._carregar()

    def _carregar(self):
        self.arvore.delete(*self.arvore.get_children())

        for lixeira_id, nome, quando in self.db.lixeira_listar():
            self.arvore.insert("", "end", iid=str(lixeira_id),
                               values=(nome, quando[:16].replace("T", " ")))

    def _restaurar(self):
        selecao = self.arvore.selection()

        if not selecao:
            return

        try:
            novo = self.db.restaurar_da_lixeira(int(selecao[0]))
        except (sqlite3.Error, ValueError, KeyError) as erro:
            messagebox.showerror("Lixeira", f"Não foi possível restaurar: {erro}",
                                 parent=self)
            return

        self._carregar()
        self.ao_restaurar(novo)

    def _descartar(self):
        selecao = self.arvore.selection()

        if selecao and messagebox.askyesno(
            "Apagar definitivamente",
            "Apagar este registro da lixeira? Não será possível restaurar.",
            parent=self
        ):
            self.db.descartar_da_lixeira(int(selecao[0]))
            self._carregar()


class JanelaBackup(tk.Toplevel):
    """Backups do banco, pacote ZIP (banco + capas) e configurações."""

    def __init__(self, master, db, ao_restaurar):
        super().__init__(master)
        configurar_tema_escuro(self)
        self.configure(bg=FUNDO_CARD)
        self.db, self.ao_restaurar = db, ao_restaurar
        self.gerenciador = GerenciadorBackup(db)
        self.title("Backup e restauração")
        self.geometry(px_geo("760x600"))
        self.minsize(px(600), px(480))
        self.transient(master)
        corpo = ttk.Frame(self, padding=14, style="Escuro.TFrame")
        corpo.pack(fill="both", expand=True)
        ttk.Label(corpo, text="Backup e restauração",
                  style="EscuroTitulo.TLabel").pack(anchor="w")
        ttk.Label(
            corpo, style="EscuroCinza.TLabel", wraplength=px(700),
            text="Os backups guardam o catálogo (itens, favoritos, coleções, "
                 "histórico). O pacote ZIP inclui também as capas. Os arquivos "
                 "de mídia não são copiados."
        ).pack(anchor="w", pady=(0, 8))

        self.arvore = ttk.Treeview(
            corpo, columns=("arquivo", "data", "tamanho"), show="headings",
            style="Escuro.Treeview", selectmode="browse", height=8)

        for col, texto, largura in (("arquivo", "Backup", 380),
                                    ("data", "Data", 150),
                                    ("tamanho", "Tamanho", 80)):
            self.arvore.heading(col, text=texto)
            self.arvore.column(col, width=largura)

        self.arvore.pack(fill="both", expand=True)
        linha = ttk.Frame(corpo, style="Escuro.TFrame")
        linha.pack(fill="x", pady=6)

        for texto, comando in (
            ("Criar backup agora", self._criar),
            ("Restaurar o selecionado...", self._restaurar_db),
            ("Exportar pacote ZIP...", self._exportar),
            ("Restaurar de ZIP...", self._restaurar_zip),
        ):
            ttk.Button(linha, text=texto, style="Escuro.TButton",
                       command=comando).pack(side="left", padx=(0, 6))

        cfg = ttk.LabelFrame(corpo, text=" Configurações ",
                             style="Escuro.TLabelframe", padding=8)
        cfg.pack(fill="x", pady=8)
        self.var_retencao = tk.StringVar(value=str(self.gerenciador.retencao()))
        self.var_intervalo = tk.StringVar(
            value=str(self.gerenciador.intervalo_horas()))
        ttk.Label(cfg, text="Manter os últimos backups automáticos:",
                  style="Escuro.TLabel").grid(row=0, column=0, sticky="w")
        ttk.Spinbox(cfg, from_=1, to=200, width=6,
                    textvariable=self.var_retencao).grid(row=0, column=1, padx=8)
        ttk.Label(cfg, text="Backup automático a cada (horas, 0 = desligado):",
                  style="Escuro.TLabel").grid(row=1, column=0, sticky="w",
                                              pady=4)
        ttk.Spinbox(cfg, from_=0, to=720, width=6,
                    textvariable=self.var_intervalo).grid(row=1, column=1, padx=8)
        ttk.Button(cfg, text="Salvar configurações", style="Escuro.TButton",
                   command=self._salvar_config).grid(row=0, column=2,
                                                     rowspan=2, padx=12)
        self.var_status = tk.StringVar(
            value=f"Pasta: {self.gerenciador.pasta}")
        ttk.Label(corpo, textvariable=self.var_status, style="EscuroCinza.TLabel",
                  wraplength=px(700)).pack(anchor="w")
        ttk.Button(corpo, text="Fechar", style="Escuro.TButton",
                   command=self.destroy).pack(anchor="e", pady=(6, 0))
        self._carregar()

    def _carregar(self):
        self.arvore.delete(*self.arvore.get_children())

        for caminho, data, tamanho in self.gerenciador.listar():
            self.arvore.insert("", "end", iid=caminho, values=(
                os.path.basename(caminho),
                datetime.fromtimestamp(data).strftime("%d/%m/%Y %H:%M"),
                formatar_tamanho(tamanho)))

    def _criar(self):
        try:
            caminho = self.gerenciador.criar_backup("manual")
        except ErroBackup as erro:
            messagebox.showerror("Backup", str(erro), parent=self)
            return

        self.var_status.set(f"Backup criado: {os.path.basename(caminho)}")
        self._carregar()

    def _salvar_config(self):
        try:
            retencao = max(1, int(self.var_retencao.get()))
            intervalo = max(0, int(self.var_intervalo.get()))
        except ValueError:
            messagebox.showwarning("Configurações", "Use números inteiros.",
                                   parent=self)
            return

        self.db.definir_preferencia(PREF_BACKUP_RETENCAO, str(retencao))
        self.db.definir_preferencia(PREF_BACKUP_INTERVALO, str(intervalo))
        self.gerenciador.aplicar_retencao(retencao)
        self.var_status.set("Configurações salvas.")
        self._carregar()

    def _confirmar_restauracao(self, origem):
        return messagebox.askyesno(
            "Restaurar backup",
            f"Substituir o catálogo atual por «{os.path.basename(origem)}»?\n\n"
            "Antes, uma cópia de segurança do catálogo atual é criada.\n"
            "Se algo falhar, nada será alterado.", parent=self)

    def _restaurar_db(self):
        selecao = self.arvore.selection()

        if not selecao:
            messagebox.showinfo("Restaurar", "Selecione um backup na lista.",
                                parent=self)
            return

        if self._confirmar_restauracao(selecao[0]):
            self._executar(lambda: self.gerenciador.restaurar_db(selecao[0]))

    def _restaurar_zip(self):
        caminho = filedialog.askopenfilename(
            parent=self, title="Escolha o pacote .zip",
            filetypes=[("Pacote de backup", "*.zip")])

        if not caminho:
            return

        try:
            manifesto = self.gerenciador.validar_zip(caminho)
        except ErroBackup as erro:
            messagebox.showerror("Pacote inválido", str(erro), parent=self)
            return

        if messagebox.askyesno(
            "Restaurar pacote",
            f"Pacote criado em {manifesto.get('criado_em', '?')} com "
            f"{manifesto.get('itens', '?')} item(ns) e "
            f"{len(manifesto.get('capas', []))} capa(s).\n\n"
            "Substituir o catálogo atual? Uma cópia de segurança é criada antes.",
            parent=self
        ):
            self._executar(lambda: self.gerenciador.restaurar_zip(caminho))

    def _executar(self, acao):
        try:
            seguranca, itens = acao()
        except ErroBackup as erro:
            messagebox.showerror("Restauração", str(erro), parent=self)
            return

        self.var_status.set(
            f"Restaurado: {itens} item(ns). Cópia de segurança: "
            f"{os.path.basename(seguranca)}")
        self._carregar()
        self.ao_restaurar()

    def _exportar(self):
        destino = filedialog.asksaveasfilename(
            parent=self, title="Exportar pacote", defaultextension=".zip",
            initialfile=f"catalogo-{datetime.now():%Y%m%d-%H%M}.zip",
            filetypes=[("Pacote de backup", "*.zip")])

        if not destino:
            return

        try:
            self.gerenciador.exportar_zip(destino)
        except ErroBackup as erro:
            messagebox.showerror("Exportar", str(erro), parent=self)
            return

        self.var_status.set(f"Pacote exportado: {destino}")


def perguntar_titulo_repetido(janela, db, nome, item, abrir_existente):
    """
    Avisa de título igual ou muito parecido. Devolve "salvar" (sem
    duplicata ou o usuário insistiu), "cancelar" ou "aberto" (o item
    existente foi aberto e a janela de origem foi fechada).
    """
    if item and normalizar_texto(item[1]) == normalizar_texto(nome):
        return "salvar"  # o nome não mudou: não é uma duplicata nova

    similares = db.itens_semelhantes(
        nome, ignorar_id=item[0] if item else None)

    if not similares:
        return "salvar"

    existente = similares[0]
    escolha = DialogoEscolha.perguntar(
        janela, "Título já cadastrado",
        f"Já existe um item com título igual ou muito parecido: "
        f"«{existente[1]}».\n\nO que deseja fazer?",
        [("abrir", "Abrir o existente"), ("salvar", "Salvar mesmo assim"),
         ("cancelar", "Cancelar")], padrao="abrir")

    if escolha == "salvar":
        return "salvar"

    if escolha == "abrir" and abrir_existente:
        card = db.obter_card(existente[0])
        janela.destroy()
        abrir_existente(card)
        return "aberto"

    return "cancelar"


# ---------- Animações: configuração, animador e notificações ----------

CHAVES_ANIMACAO = (
    ("anim_ativas", "Animações da interface", True),
    ("anim_zoom", "Zoom e sobreposição das capas", True),
    ("anim_autoplay", "Avanço automático dos carrosséis", True),
    ("anim_transicoes", "Transições entre telas", True),
    ("anim_expansao", "Expansão suave das pastas e arquivos", True),
)
PREF_TOAST_SEGUNDOS = "anim_toast_segundos"
TOAST_SEGUNDOS_PADRAO = 3


class ConfigAnimacao:
    """
    Única fonte das preferências de animação (persistidas na tabela
    `preferencias`). O resto do código só chama `ativo(chave)`: a chave
    mestre «anim_ativas» desliga todos os efeitos decorativos de uma vez.
    """

    def __init__(self):
        self._db = None
        self._valores = {c: padrao for c, _, padrao in CHAVES_ANIMACAO}
        self.toast_segundos = TOAST_SEGUNDOS_PADRAO

    def vincular(self, db):
        self._db = db

        for chave, _, padrao in CHAVES_ANIMACAO:
            salvo = db.obter_preferencia(chave, None)
            self._valores[chave] = padrao if salvo is None else salvo == "1"

        try:
            self.toast_segundos = max(1, min(30, int(
                db.obter_preferencia(PREF_TOAST_SEGUNDOS, TOAST_SEGUNDOS_PADRAO)
            )))
        except (TypeError, ValueError):
            self.toast_segundos = TOAST_SEGUNDOS_PADRAO

    def ativo(self, chave="anim_ativas"):
        if chave == "anim_ativas":
            return self._valores["anim_ativas"]

        return self._valores["anim_ativas"] and self._valores.get(chave, True)

    def valor(self, chave):
        return self._valores[chave]

    def definir(self, chave, valor):
        self._valores[chave] = bool(valor)

        if self._db is not None:
            self._db.definir_preferencia(chave, "1" if valor else "0")

    def definir_toast_segundos(self, segundos):
        self.toast_segundos = max(1, min(30, int(segundos)))

        if self._db is not None:
            self._db.definir_preferencia(
                PREF_TOAST_SEGUNDOS, str(self.toast_segundos))


CONFIG_ANIM = ConfigAnimacao()


class Animador:
    """
    Uma animação por vez para um widget, guiada pelo relógio (a duração é
    respeitada mesmo em máquinas lentas) e agendada com after(). Iniciar
    outra animação cancela a anterior; destruir o widget cancela tudo.
    Com a animação desligada, executa só o quadro final.
    """

    INTERVALO_MS = 16

    def __init__(self, widget):
        self.widget = widget
        self.job = None
        self._geracao = 0

    @property
    def ocupado(self):
        return self.job is not None

    def cancelar(self):
        self._geracao += 1

        if self.job is not None:
            cancelar_job(self.widget, self.job)
            self.job = None

    def rodar(self, duracao_ms, quadro, fim=None, chave=None, suave=True):
        """quadro(t) recebe 0..1 (já suavizado). chave: preferência que o liga."""
        self.cancelar()
        geracao = self._geracao

        if not CONFIG_ANIM.ativo(chave or "anim_ativas") or duracao_ms <= 0:
            if widget_existe(self.widget):
                quadro(1.0)

                if fim:
                    fim()
            return

        inicio = time.monotonic()

        def passo():
            self.job = None

            if geracao != self._geracao or not widget_existe(self.widget):
                return

            t = min(1.0, (time.monotonic() - inicio) * 1000 / duracao_ms)
            quadro(0.5 - 0.5 * math.cos(math.pi * t) if suave else t)

            if t < 1.0:
                self.job = self.widget.after(self.INTERVALO_MS, passo)
            elif fim:
                fim()

        passo()


def misturar_cor(origem, destino, t):
    """Interpola duas cores '#rrggbb'."""
    a = [int(origem[i:i + 2], 16) for i in (1, 3, 5)]
    b = [int(destino[i:i + 2], 16) for i in (1, 3, 5)]
    return "#%02x%02x%02x" % tuple(round(x + (y - x) * t) for x, y in zip(a, b))


class Notificador:
    """
    Notificações temporárias dentro da janela principal (rodapé, centro):
    entram com deslocamento + fade de cor, ficam um tempo proporcional ao
    texto e saem suavemente. No máximo MAXIMO ao mesmo tempo; a mais
    antiga sai se passar disso. Uma ação opcional (ex.: «Desfazer»).
    """

    MAXIMO = 3
    ENTRADA_MS = 180
    SAIDA_MS = 160
    COR_FUNDO = {"info": "#2a2a2a", "ok": "#1f3a26", "erro": "#4a1a1a"}
    atual = None

    def __init__(self, root):
        self.root = root
        self.toasts = []          # mais antigo primeiro
        Notificador.atual = self

    def _duracao(self, texto, tipo, acao):
        ms = CONFIG_ANIM.toast_segundos * 1000 + min(3000, 30 * len(texto))

        if tipo == "erro":
            ms += 2000

        return max(ms, AVISO_DESFAZER_MS) if acao else ms

    def mostrar(self, texto, tipo="info", acao=None, chave=None):
        """acao = (rótulo, callback). chave evita empilhar o mesmo aviso."""
        if not widget_existe(self.root):
            return None

        chave = chave or texto

        for t in self.toasts:
            if t["chave"] == chave and not t["saindo"]:
                t["rotulo"].configure(text=texto)
                self._reiniciar_tempo(t, texto, tipo, acao)
                return t

        while len([t for t in self.toasts if not t["saindo"]]) >= self.MAXIMO:
            antigo = next(t for t in self.toasts if not t["saindo"])
            self._remover(antigo, animar=False)

        cor = self.COR_FUNDO.get(tipo, self.COR_FUNDO["info"])
        quadro = tk.Frame(self.root, bg=cor, highlightthickness=1,
                          highlightbackground="#444444")
        rotulo = tk.Label(quadro, text=texto, bg=cor, fg="white",
                          font=("Segoe UI", 10), wraplength=px(520),
                          justify="left")
        rotulo.pack(side="left", padx=(12, 12), pady=8)
        toast = {
            "quadro": quadro, "rotulo": rotulo, "cor": cor, "chave": chave,
            "saindo": False, "job": None, "botao": None,
            "animador": Animador(quadro), "progresso": 0.0,
        }

        if acao:
            rotulo_acao, callback = acao
            botao = tk.Button(
                quadro, text=rotulo_acao, bd=0, bg=COR_DESTAQUE, fg="white",
                activebackground=COR_BOTAO_NORMAL_ATIVO,
                activeforeground="white", font=("Segoe UI", 9, "bold"),
                padx=12, pady=3, cursor="hand2",
                command=lambda: (self._remover(toast), callback())
            )
            botao.pack(side="left", padx=(0, 10))
            toast["botao"] = botao

        tk.Button(
            quadro, text="✕", bd=0, bg=cor, fg=COR_APAGADA,
            activebackground=cor, activeforeground="white",
            command=lambda: self._remover(toast), cursor="hand2"
        ).pack(side="left", padx=(0, 8))
        self.toasts.append(toast)
        self._reposicionar()
        toast["animador"].rodar(
            self.ENTRADA_MS, lambda t, x=toast: self._quadro(x, t),
            chave="anim_ativas")
        self._reiniciar_tempo(toast, texto, tipo, acao)
        return toast

    def _reiniciar_tempo(self, toast, texto, tipo, acao):
        cancelar_job(self.root, toast["job"])
        toast["job"] = self.root.after(
            self._duracao(texto, tipo, acao), lambda: self._remover(toast))

    def _quadro(self, toast, t):
        """t: 0 (escondido) .. 1 (visível). Desloca e escurece/clareia."""
        if not widget_existe(toast["quadro"]):
            return

        toast["progresso"] = t
        fundo = misturar_cor(FUNDO, toast["cor"], t)
        toast["quadro"].configure(bg=fundo)

        for filho in toast["quadro"].winfo_children():
            if filho is not toast["botao"]:
                filho.configure(bg=fundo)

        toast["rotulo"].configure(fg=misturar_cor(FUNDO, "#ffffff", t))
        self._reposicionar()

    def _reposicionar(self):
        deslocamento = 14

        for pos, toast in enumerate(reversed(
            [t for t in self.toasts if widget_existe(t["quadro"])]
        )):
            quadro = toast["quadro"]
            quadro.update_idletasks()
            y = -16 - sum(
                t["quadro"].winfo_reqheight() + 8
                for t in list(reversed(self.toasts))[:pos]
                if widget_existe(t["quadro"]))
            y += int(deslocamento * (1 - toast["progresso"]))
            quadro.place(relx=0.5, rely=1.0, anchor="s", y=y)
            quadro.lift()

    def _remover(self, toast, animar=True):
        if toast["saindo"] or toast not in self.toasts:
            return

        toast["saindo"] = True
        cancelar_job(self.root, toast["job"])
        toast["job"] = None

        def concluir():
            if toast in self.toasts:
                self.toasts.remove(toast)

            if widget_existe(toast["quadro"]):
                toast["quadro"].destroy()

            self._reposicionar()

        if not animar or not widget_existe(toast["quadro"]):
            toast["animador"].cancelar()
            concluir()
            return

        inicio = toast["progresso"]
        toast["animador"].rodar(
            self.SAIDA_MS,
            lambda t: self._quadro(toast, inicio * (1 - t)),
            fim=concluir, chave="anim_ativas")


def notificar(texto, tipo="info", acao=None, chave=None):
    """Mostra uma notificação se houver janela principal; senão, ignora."""
    centro = Notificador.atual

    if centro is None or not widget_existe(centro.root):
        return None

    return centro.mostrar(texto, tipo, acao, chave)


class IndicadorOcupado:
    """
    Indicador discreto de operação em andamento: um quadro de «spinner»
    antes do texto («⠋ Buscando...») que gira sozinho, com limite de tempo
    para nunca girar indefinidamente. Não cria widgets: só escreve no
    rótulo informado, então o layout não muda. Com as animações desligadas
    mostra um «⏳» fixo.
    """

    QUADROS = "⠋⠙⠹⠸⠼⠴⠦⠧⠇⠏"
    INTERVALO_MS = 100

    def __init__(self, widget, escrever, limite_s=45, ao_estourar=None):
        self.widget = widget
        self.escrever = escrever
        self.limite_s = limite_s
        self.ao_estourar = ao_estourar
        self.texto = ""
        self.ativo = False
        self._job = None
        self._inicio = 0.0
        self._quadro = 0

    def iniciar(self, texto):
        self.parar()
        self.texto = texto
        self.ativo = True
        self._inicio = time.monotonic()
        self._quadro = 0
        self._tick()

    def atualizar_texto(self, texto):
        self.texto = texto

        if self.ativo:
            self._escrever_agora()

    def _escrever_agora(self):
        if not widget_existe(self.widget):
            return

        simbolo = (
            self.QUADROS[self._quadro % len(self.QUADROS)]
            if CONFIG_ANIM.ativo() else "⏳"
        )
        self.escrever(f"{simbolo} {self.texto}")

    def _tick(self):
        self._job = None

        if not self.ativo or not widget_existe(self.widget):
            return

        if time.monotonic() - self._inicio > self.limite_s:
            self.parar()

            if self.ao_estourar:
                self.ao_estourar()

            return

        self._escrever_agora()
        self._quadro += 1
        self._job = self.widget.after(self.INTERVALO_MS, self._tick)

    def parar(self):
        self.ativo = False

        if self._job is not None:
            cancelar_job(self.widget, self._job)
            self._job = None


class CacheFotos:
    """
    Cache de capas em dois níveis.

    - _bases: cada arquivo é lido do disco e decodificado UMA única vez,
      já reduzido ao maior tamanho usado (zoom do hover). Antes, cada
      tamanho novo (e o hover gera vários por card) relia o arquivo.
    - _fotos: PhotoImage por (capa, largura, altura), com limite LRU. Antes
      o dicionário crescia sem parar. Os widgets guardam a própria
      referência, então remover do cache não apaga o que está na tela.
    - _prontas: a mesma thread que lê a capa já a redimensiona para os
      tamanhos que a tela usa (grade e as escalas do carrossel). Assim a
      interface só converte a imagem pronta em PhotoImage, sem ler nem
      redimensionar nada: era isso que engasgava ao rolar os carrosséis.
    """

    MAX_FOTOS = 500
    MAX_BASES = 240
    MAX_PRONTAS = 1200
    ESCALAS_PRONTAS = (1.0, 0.9, 0.8, 0.7)   # grade e carrosséis
    TAM_BASE = (
        int(TAM_CAPA[0] * ESCALA_MAX_CAPA),
        int(TAM_CAPA[1] * ESCALA_MAX_CAPA)
    )

    def __init__(self):
        self._fotos = OrderedDict()
        self._bases = OrderedDict()
        self._prontas = OrderedDict()       # (capa, larg, alt) -> PIL.Image
        self._lock = threading.RLock()      # protege _bases e a fila
        self._fila = deque()                # capas a decodificar em 2º plano
        self._worker = None
        self._placeholders = {}

    # ----- decodificação em segundo plano (só a base; PhotoImage é no Tk) -----

    def base_pronta(self, capa_path):
        """True se a capa já foi lida (ou se sabemos que não há arquivo)."""
        with self._lock:
            return (capa_path or "") in self._bases or not capa_path

    def pre_carregar(self, caminhos, urgente=False):
        """
        Pede a leitura das capas por uma thread própria. Não bloqueia a
        interface: ao rolar rápido o Tk só monta imagens já decodificadas.
        `urgente`: vai para a frente da fila (as mais recentes primeiro).
        """
        if not PIL_DISPONIVEL:
            return

        with self._lock:
            for caminho in caminhos:
                if not caminho or caminho in self._bases:
                    continue

                if caminho in self._fila:
                    if urgente:
                        self._fila.remove(caminho)
                    else:
                        continue

                (self._fila.appendleft if urgente else self._fila.append)(
                    caminho)

            if self._fila and (
                self._worker is None or not self._worker.is_alive()
            ):
                self._worker = threading.Thread(
                    target=self._trabalhar, daemon=True)
                self._worker.start()

    def _trabalhar(self):
        while True:
            with self._lock:
                if not self._fila:
                    self._worker = None
                    return

                caminho = self._fila.popleft()

            try:
                base = self._base(caminho)

                if base is not None:
                    for escala in self.ESCALAS_PRONTAS:
                        self._preparar(caminho, base, *self.tamanho_em(escala))
            except Exception:
                pass

    @staticmethod
    def tamanho_em(escala):
        """Tamanho exato da capa nessa escala (o mesmo usado ao desenhar)."""
        return (
            max(1, int(TAM_CAPA[0] * escala)),
            max(1, int(TAM_CAPA[1] * escala)))

    def _preparar(self, capa_path, base, largura, altura):
        """Redimensiona a base (fora da interface) e guarda o resultado."""
        chave = (capa_path, largura, altura)

        with self._lock:
            if chave in self._prontas:
                return

        if base.size == (largura, altura):
            imagem = base
        else:
            imagem = base.resize((largura, altura), FILTRO_REDIM)

        with self._lock:
            self._prontas[chave] = imagem

            if len(self._prontas) > self.MAX_PRONTAS:
                self._prontas.popitem(last=False)

    def _pronta(self, capa_path, largura, altura):
        with self._lock:
            return self._prontas.get((capa_path or "", largura, altura))

    def foto_pronta(self, capa_path, largura, altura):
        """
        Como foto(), mas devolve None (sem ler nada do disco) se a capa
        ainda não foi lida; nesse caso pede a leitura em segundo plano.
        """
        chave = (capa_path or "", largura, altura)

        if (
            chave in self._fotos or not PIL_DISPONIVEL
            or self._pronta(capa_path, largura, altura) is not None
        ):
            return self.foto(capa_path, largura, altura)

        if not self.base_pronta(capa_path):
            self.pre_carregar([capa_path], urgente=True)
            return None

        return self.foto(capa_path, largura, altura)

    def placeholder(self, largura, altura):
        """Retângulo cinza (capa ainda carregando), compartilhado."""
        chave = (largura, altura)
        foto = self._placeholders.get(chave)

        if foto is None:
            if PIL_DISPONIVEL:
                foto = ImageTk.PhotoImage(
                    Image.new("RGB", (largura, altura), "#2a2a2a"))
            else:
                foto = tk.PhotoImage(width=largura, height=altura)
                foto.put("#2a2a2a", to=(0, 0, largura, altura))

            self._placeholders[chave] = foto

        return foto

    def foto_hover_pronta(self, capa_path, largura, altura, passo, zoom=True):
        """
        Como foto_hover, mas devolve None (sem decodificar nada) se a
        capa ainda não foi lida; quem chama mostra o placeholder e tenta
        de novo quando base_pronta() for True.
        """
        if not PIL_DISPONIVEL:
            return self.foto_hover(capa_path, largura, altura, passo, zoom)

        if not self.base_pronta(capa_path):
            return None

        return self.foto_hover(capa_path, largura, altura, passo, zoom)

    def foto(self, capa_path, largura, altura):
        chave = (capa_path or "", largura, altura)
        foto = self._fotos.get(chave)

        if foto is not None:
            self._fotos.move_to_end(chave)
            return foto

        foto = self._criar_foto(capa_path, largura, altura)
        self._fotos[chave] = foto

        if len(self._fotos) > self.MAX_FOTOS:
            self._fotos.popitem(last=False)

        return foto

    def _base(self, capa_path):
        """Imagem decodificada, ou None se não houver arquivo válido."""
        with self._lock:
            if capa_path in self._bases:
                self._bases.move_to_end(capa_path)
                return self._bases[capa_path]

        base = None

        # A leitura pesada fica FORA do lock (a thread e a interface
        # podem pedir capas diferentes ao mesmo tempo).
        if capa_path and os.path.exists(capa_path):
            try:
                with Image.open(capa_path) as original:
                    original.draft(
                        "RGB", (self.TAM_BASE[0] * 2, self.TAM_BASE[1] * 2))
                    base = enquadrar_capa_auto(original, self.TAM_BASE)
            except Exception:
                base = None

        with self._lock:
            self._bases.setdefault(capa_path, base)
            base = self._bases[capa_path]

            if len(self._bases) > self.MAX_BASES:
                self._bases.popitem(last=False)

        return base

    PASSOS_HOVER = 6
    ZOOM_HOVER = 0.08          # +8% no máximo (dentro de uma caixa fixa)
    ESCURECER_HOVER = 0.62     # fração de preto na sobreposição completa

    def foto_hover(self, capa_path, largura, altura, passo, zoom=True):
        """
        Capa na caixa fixa largura×altura com zoom suave (recortado no
        centro, sem distorcer) e escurecida progressivamente. passo vai de
        0 (original) a PASSOS_HOVER. Fica no mesmo cache LRU das fotos,
        então repetir o hover não gera imagens novamente.
        """
        passo = max(0, min(self.PASSOS_HOVER, int(passo)))
        chave = (capa_path or "", largura, altura, ("h", passo, bool(zoom)))
        foto = self._fotos.get(chave)

        if foto is not None:
            self._fotos.move_to_end(chave)
            return foto

        if not PIL_DISPONIVEL:
            return self.foto(capa_path, largura, altura)

        fracao = passo / self.PASSOS_HOVER
        escala = 1.0 + (self.ZOOM_HOVER * fracao if zoom else 0.0)
        pronta = (
            self._pronta(capa_path, largura, altura) if escala == 1.0 else None)
        base = None if pronta is not None else self._base(capa_path)

        if pronta is not None:
            imagem = pronta
        elif base is None:
            imagem = Image.new("RGB", (largura, altura), "#333333")
        else:
            tam = (round(largura * escala), round(altura * escala))
            imagem = base.resize(tam, FILTRO_REDIM)
            esq = (tam[0] - largura) // 2
            topo = (tam[1] - altura) // 2
            imagem = imagem.crop((esq, topo, esq + largura, topo + altura))

        if fracao > 0:
            imagem = Image.blend(
                imagem, Image.new("RGB", imagem.size, "#000000"),
                self.ESCURECER_HOVER * fracao
            )

        foto = ImageTk.PhotoImage(imagem)
        self._fotos[chave] = foto

        if len(self._fotos) > self.MAX_FOTOS:
            self._fotos.popitem(last=False)

        return foto

    def _criar_foto(self, capa_path, largura, altura):
        if not PIL_DISPONIVEL:
            foto = tk.PhotoImage(width=largura, height=altura)
            foto.put("#333333", to=(0, 0, largura, altura))
            return foto

        imagem = self._pronta(capa_path, largura, altura)

        if imagem is None:
            base = self._base(capa_path)

            if base is None:
                imagem = Image.new("RGB", (largura, altura), "#333333")
            elif base.size == (largura, altura):
                imagem = base
            else:
                imagem = base.resize((largura, altura), FILTRO_REDIM)

        return ImageTk.PhotoImage(imagem)


def obter_foto(capa_path, largura, altura, cache):
    return cache.foto(capa_path, largura, altura)


# ---------- Cards ----------

class AcoesItem:
    """
    Callbacks de favorito/coleções/menu repassados à camada visual (cards
    e carrosséis), para que ela não conheça o banco nem o App.
    """

    def __init__(
        self, eh_favorito, alternar_favorito, abrir_colecoes, menu_contexto
    ):
        self.eh_favorito = eh_favorito
        self.alternar_favorito = alternar_favorito
        self.abrir_colecoes = abrir_colecoes
        self.menu_contexto = menu_contexto
        # Seleção múltipla (definidos pelo App quando o modo é ativado).
        self.modo_selecao = lambda: False
        self.esta_selecionado = lambda item_id: False


BOTAO_MENU_CONTEXTO = "<Button-2>" if platform.system() == "Darwin" else "<Button-3>"


class CardWidget(tk.Frame):
    def __init__(
        self, master, item, on_click, on_edit, on_delete, img_cache,
        acoes=None, favorito=False, assincrono=False
    ):
        super().__init__(
            master,
            bg=FUNDO_CARD,
            width=TAM_CAPA[0] + px(16),
            height=TAM_CAPA[1] + px(80)
        )

        self.item = item
        self.on_edit = on_edit
        self.on_delete = on_delete
        self.imagem_pendente = False
        self.on_click = on_click
        self.img_cache = img_cache
        self.acoes = acoes
        self.capa_path = item[3]
        self.btn_favorito = None
        self.selecionado = False
        self.pack_propagate(False)

        # Caixa fixa da capa: o zoom/sobreposição acontece dentro dela e
        # nunca muda o tamanho do card nem empurra o layout.
        largura, altura = TAM_CAPA
        self.lbl_img = tk.Canvas(
            self, width=largura, height=altura, bg=FUNDO_CARD,
            highlightthickness=0, bd=0, cursor="hand2"
        )
        self.lbl_img.pack(pady=(6, 4))
        self._passo_hover = 0
        foto = self._foto_inicial(assincrono)
        self._id_imagem = self.lbl_img.create_image(
            0, 0, image=foto, anchor="nw", tags="capa")
        self.lbl_img.image = foto
        self._t_hover = 0.0
        self._zonas = {}
        self._animador_hover = Animador(self)

        self.lbl_nome = tk.Label(
            self,
            text=item[1],
            bg=FUNDO_CARD,
            fg="white",
            font=("Segoe UI", 9, "bold"),
            wraplength=TAM_CAPA[0],
            justify="center"
        )
        self.lbl_nome.pack()

        self.lbl_contagem = tk.Label(
            self,
            text=f"{contar_total_arquivos(item[2])} arquivo(s)",
            bg=FUNDO_CARD,
            fg="#888888",
            font=("Segoe UI", 8)
        )
        self.lbl_contagem.pack()

        botoes = tk.Frame(self, bg=FUNDO_CARD)
        botoes.pack(pady=(2, 0))

        # Cada controle é um Button próprio: o clique nele não chega ao
        # <Button-1> do card, então não abre os detalhes junto.
        if acoes is not None:
            self.btn_favorito = tk.Button(
                botoes, command=self._alternar_favorito,
                bd=0, bg=FUNDO_CARD, activebackground="#333",
                font=("Segoe UI", 11), cursor="hand2"
            )
            self.btn_favorito.pack(side="left", padx=2)
            self.definir_favorito(favorito)

            tk.Button(
                botoes, text="📁",
                command=lambda: acoes.abrir_colecoes(self.item),
                bd=0, bg=FUNDO_CARD, fg="white", activebackground="#333",
                cursor="hand2"
            ).pack(side="left", padx=2)

        tk.Button(
            botoes, text="✏️", command=lambda: self.on_edit(self.item),
            bd=0, bg=FUNDO_CARD, fg="white", activebackground="#333"
        ).pack(side="left", padx=2)

        tk.Button(
            botoes, text="🗑️", command=lambda: self.on_delete(self.item),
            bd=0, bg=FUNDO_CARD, fg="white", activebackground="#333"
        ).pack(side="left", padx=2)

        for widget in (self, self.lbl_nome):
            widget.bind("<Button-1>", lambda e: self.on_click(self.item))

        for widget in (self, self.lbl_img, self.lbl_nome):
            if acoes is not None:
                widget.bind(
                    BOTAO_MENU_CONTEXTO,
                    lambda e: acoes.menu_contexto(e, self.item)
                )

        # Cada evento da capa é decidido por posição (botão favorito,
        # botão Detalhes ou o resto da capa), sem depender da ordem em que
        # o Tk despacha item e canvas: um clique nunca dispara duas ações.
        self.lbl_img.bind("<Button-1>", self._ao_clicar_capa)
        self.lbl_img.bind("<Enter>", lambda e: self._entrar_hover())
        self.lbl_img.bind("<Leave>", lambda e: self._sair_hover())
        self.bind("<Destroy>", self._ao_destruir, add="+")

        if acoes is not None:
            self.definir_selecionado(acoes.esta_selecionado(item[0]))

    # ----- reaproveitamento (grade virtualizada) -----

    def _foto_inicial(self, assincrono):
        """Capa já decodificada, ou o placeholder (e fica pendente)."""
        if not assincrono:
            self.imagem_pendente = False
            return self._foto_hover(0)

        foto = self.img_cache.foto_hover_pronta(
            self.capa_path, TAM_CAPA[0], TAM_CAPA[1], 0,
            zoom=self._zoom_permitido())

        if foto is None:
            self.imagem_pendente = True
            self.img_cache.pre_carregar([self.capa_path], urgente=True)
            return self.img_cache.placeholder(*TAM_CAPA)

        self.imagem_pendente = False
        return foto

    def completar_imagem(self):
        """Troca o placeholder pela capa quando ela ficar pronta."""
        if not self.imagem_pendente:
            return True

        if not widget_existe(self.lbl_img):
            return True

        foto = self.img_cache.foto_hover_pronta(
            self.capa_path, TAM_CAPA[0], TAM_CAPA[1], 0,
            zoom=self._zoom_permitido())

        if foto is None:
            return False

        self.imagem_pendente = False
        self.lbl_img.itemconfigure(self._id_imagem, image=foto)
        self.lbl_img.image = foto
        return True

    def definir_item(self, item, favorito=False):
        """
        Reutiliza este card (e seus widgets) para outro item: nada é
        destruído nem recriado. Devolve True se a capa ficou pendente.
        """
        self._animador_hover.cancelar()
        self._remover_sobreposicao()
        self._t_hover = 0.0
        self._passo_hover = 0
        self.item = item
        self.capa_path = item[3]
        self.lbl_contagem.configure(
            text=f"{contar_total_arquivos(item[2])} arquivo(s)")
        self.definir_favorito(favorito)
        self.definir_selecionado(
            self.acoes.esta_selecionado(item[0])
            if self.acoes is not None else False)
        foto = self._foto_inicial(True)
        self.lbl_img.itemconfigure(self._id_imagem, image=foto)
        self.lbl_img.image = foto
        return self.imagem_pendente

    def definir_selecionado(self, selecionado):
        self.selecionado = bool(selecionado)
        self.configure(
            highlightthickness=3 if selecionado else 0,
            highlightbackground=COR_DESTAQUE, highlightcolor=COR_DESTAQUE
        )
        self.lbl_nome.configure(
            text=("✔ " if selecionado else "") + self.item[1],
            fg=COR_FAVORITO if selecionado else "white"
        )

    def definir_favorito(self, favorito):
        self.favorito = bool(favorito)

        if self.btn_favorito is not None and widget_existe(self.btn_favorito):
            self.btn_favorito.configure(
                text="♥" if favorito else "♡",
                fg=COR_FAVORITO if favorito else COR_APAGADA,
                activeforeground=COR_FAVORITO if favorito else "white"
            )

        glifo = getattr(self, "_glifo_fav", None)

        if glifo is not None and widget_existe(self.lbl_img):
            self.lbl_img.itemconfigure(
                glifo, text="♥" if favorito else "♡")

    def _alternar_favorito(self):
        if self.acoes is not None:
            self.acoes.alternar_favorito(self.item)

    def _ao_destruir(self, event):
        if event.widget is self:
            self._animador_hover.cancelar()

    # ----- hover: zoom suave + sobreposição escura -----

    DURACAO_HOVER_MS = 180
    LARGURA_MIN_ZOOM = 640      # janelas menores: sem zoom, só sobreposição

    def _foto_hover(self, passo):
        return self.img_cache.foto_hover(
            self.capa_path, TAM_CAPA[0], TAM_CAPA[1], passo,
            zoom=self._zoom_permitido()
        )

    def _zoom_permitido(self):
        try:
            return self.winfo_toplevel().winfo_width() >= self.LARGURA_MIN_ZOOM
        except tk.TclError:
            return False

    PAUSA_HOVER_APOS_ROLAGEM_S = 0.15

    def _hover_permitido(self):
        if not CONFIG_ANIM.ativo("anim_zoom"):
            return False

        # Rolando com o mouse parado sobre a grade, cada card que passa
        # sob o cursor dispararia zoom + sobreposição: custoso e inútil.
        if (
            time.monotonic() - getattr(self.master, "_ultima_rolagem", 0.0)
            < self.PAUSA_HOVER_APOS_ROLAGEM_S
        ):
            return False

        return not (self.acoes is not None and self.acoes.modo_selecao())

    def _entrar_hover(self):
        if not self._hover_permitido():
            return

        self._criar_sobreposicao()
        self._ir_para_hover(1.0)

    def _sair_hover(self):
        self._ir_para_hover(0.0, remover_ao_fim=True)

    def _ir_para_hover(self, destino, remover_ao_fim=False):
        origem = self._t_hover
        duracao = int(self.DURACAO_HOVER_MS * abs(destino - origem))

        def quadro(t):
            self._aplicar_hover(origem + (destino - origem) * t)

        def fim():
            if remover_ao_fim and destino == 0.0:
                self._remover_sobreposicao()

        self._animador_hover.rodar(
            duracao, quadro, fim=fim, chave="anim_zoom")

    def _aplicar_hover(self, t):
        if not widget_existe(self.lbl_img):
            return

        self._t_hover = t
        passo = round(t * CacheFotos.PASSOS_HOVER)

        if passo != self._passo_hover:
            self._passo_hover = passo
            foto = self._foto_hover(passo)
            self.lbl_img.itemconfigure(self._id_imagem, image=foto)
            self.lbl_img.image = foto

        # Texto e botões "surgem" interpolando da cor do fundo escurecido.
        mistura = max(0.0, min(1.0, (t - 0.15) / 0.85))

        for etiqueta, cor in (
            ("ov_titulo", "#ffffff"), ("ov_generos", "#d0d0d0"),
            ("ov_texto_btn", "#ffffff"),
        ):
            self.lbl_img.itemconfigure(
                etiqueta, fill=misturar_cor("#1c1c1c", cor, mistura))

        self.lbl_img.itemconfigure(
            "ov_fundo_det", fill=misturar_cor("#1c1c1c", COR_DESTAQUE, mistura))
        self.lbl_img.itemconfigure(
            "ov_fundo_fav", fill=misturar_cor("#1c1c1c", "#2b2b2b", mistura),
            outline=misturar_cor("#1c1c1c", "#777777", mistura))

    def _criar_sobreposicao(self):
        c = self.lbl_img

        if c.find_withtag("ov"):
            return

        largura, altura = TAM_CAPA
        c.create_text(
            largura / 2, altura * 0.34, text=self.item[1],
            width=largura - 20, justify="center", anchor="center",
            font=("Segoe UI", 10, "bold"), fill="#1c1c1c",
            tags=("ov", "ov_titulo"))
        generos = ", ".join(partes_tags(self.item[5] or "")[:3])

        if generos:
            c.create_text(
                largura / 2, altura * 0.58, text=generos,
                width=largura - 20, justify="center", anchor="center",
                font=("Segoe UI", 8), fill="#1c1c1c",
                tags=("ov", "ov_generos"))

        self._zonas = {}
        y0, y1 = altura - 46, altura - 14

        if self.acoes is not None:
            self._zonas["fav"] = (12, y0, 12 + 32, y1)
            c.create_oval(
                *self._zonas["fav"], fill="#1c1c1c", outline="#1c1c1c",
                tags=("ov", "ov_fundo_fav"))
            self._glifo_fav = c.create_text(
                28, (y0 + y1) / 2, text="♥" if self.favorito else "♡",
                font=("Segoe UI", 13), fill="#1c1c1c",
                tags=("ov", "ov_texto_btn"))

        self._zonas["det"] = (52, y0, largura - 12, y1)
        c.create_rectangle(
            *self._zonas["det"], fill="#1c1c1c", outline="",
            tags=("ov", "ov_fundo_det"))
        c.create_text(
            (52 + largura - 12) / 2, (y0 + y1) / 2, text="Detalhes",
            font=("Segoe UI", 9, "bold"), fill="#1c1c1c",
            tags=("ov", "ov_texto_btn"))

    def _remover_sobreposicao(self):
        if widget_existe(self.lbl_img):
            self.lbl_img.delete("ov")

        self._zonas = {}

    def _zona_em(self, x, y):
        for nome, (x0, y0, x1, y1) in self._zonas.items():
            if x0 <= x <= x1 and y0 <= y <= y1:
                return nome

        return None

    def _ao_clicar_capa(self, event):
        # Os botões só valem com a sobreposição já visível.
        zona = self._zona_em(event.x, event.y) if self._t_hover >= 0.5 else None

        if zona == "fav":
            self._alternar_favorito()
        else:
            self.on_click(self.item)


# ---------- Configurações de animação ----------

class JanelaAnimacoes(tk.Toplevel):
    """
    Preferências de animação. Cada mudança vale na hora e é gravada no
    banco; desligar um efeito não remove função nenhuma (os botões e
    atalhos continuam funcionando, só sem movimento).
    """

    def __init__(self, master):
        super().__init__(master)
        self.title("Animações")
        self.resizable(False, False)
        self.transient(master)
        self.configure(padx=16, pady=14)
        self._vars = {}
        self._checks = {}

        ttk.Label(
            self, text="Efeitos visuais da interface",
            font=("Segoe UI", 11, "bold")
        ).pack(anchor="w", pady=(0, 8))

        for chave, rotulo, _ in CHAVES_ANIMACAO:
            var = tk.BooleanVar(value=CONFIG_ANIM.valor(chave))
            self._vars[chave] = var
            check = ttk.Checkbutton(
                self, text=rotulo, variable=var,
                command=lambda c=chave: self._alterou(c))
            check.pack(anchor="w", pady=2,
                       padx=0 if chave == "anim_ativas" else 22)
            self._checks[chave] = check

        linha = ttk.Frame(self)
        linha.pack(anchor="w", pady=(10, 0), fill="x")
        ttk.Label(linha, text="Duração das notificações (segundos):").pack(
            side="left")
        self.var_toast = tk.IntVar(value=CONFIG_ANIM.toast_segundos)
        ttk.Spinbox(
            linha, from_=1, to=30, width=4, textvariable=self.var_toast,
            command=self._alterou_toast
        ).pack(side="left", padx=8)

        botoes = ttk.Frame(self)
        botoes.pack(fill="x", pady=(14, 0))
        ttk.Button(botoes, text="Fechar", command=self.destroy).pack(
            side="right")
        ttk.Button(
            botoes, text="Restaurar padrões", command=self._restaurar
        ).pack(side="right", padx=6)
        ttk.Button(
            botoes, text="Testar notificação",
            command=lambda: notificar(
                "Esta é uma notificação de teste.", "info", chave="teste")
        ).pack(side="left")

        self._atualizar_estados()
        self.bind("<Escape>", lambda e: self.destroy())

    def _alterou(self, chave):
        CONFIG_ANIM.definir(chave, self._vars[chave].get())
        self._atualizar_estados()

    def _alterou_toast(self):
        try:
            CONFIG_ANIM.definir_toast_segundos(int(self.var_toast.get()))
        except (tk.TclError, ValueError):
            pass

    def _atualizar_estados(self):
        mestre = self._vars["anim_ativas"].get()

        for chave, check in self._checks.items():
            if chave != "anim_ativas":
                check.state(["!disabled"] if mestre else ["disabled"])

    def _restaurar(self):
        for chave, _, padrao in CHAVES_ANIMACAO:
            CONFIG_ANIM.definir(chave, padrao)
            self._vars[chave].set(padrao)

        CONFIG_ANIM.definir_toast_segundos(TOAST_SEGUNDOS_PADRAO)
        self.var_toast.set(TOAST_SEGUNDOS_PADRAO)
        self._atualizar_estados()


# ---------- Cadastro ----------

class FaixaTmdb(ttk.Frame):
    """
    Faixa do cadastro (opção B): busca no TMDB sozinha quando o item é
    filme, série, anime etc., preenche só os campos vazios e mostra as
    capas das opções mais prováveis; um clique numa capa troca os dados.
    «Usar outra fonte» abre a Pesquisar metadados; «Desfazer» devolve os
    campos ao que eram. O `host` é o formulário (JanelaCadastro ou
    AssistenteCadastro): var_nome, var_tipo, var_generos..., texto_sinopse,
    capa_selecionada, grupos, _gravar_capa e _definir_capa.
    """

    FUNDO_OK = "#10251a"
    BORDA_OK = "#2f7d43"
    FUNDO_AVISO = "#2a2410"
    BORDA_AVISO = "#8a6d1a"
    VERDE = "#6fd68a"
    AMARELO = "#f5c518"

    def __init__(self, pai, host, estilo=None):
        super().__init__(pai, **({"style": estilo} if estilo else {}))
        self.host = host
        self._fila = queue.Queue()
        self._geracao = 0
        self._cancelamento = threading.Event()
        self._job_espera = None
        self._job_fila = None
        self._escrevendo = False
        self._ultima_chave = None
        self._pausado_em = None     # nome em que o usuário clicou «Desfazer»
        self._opcoes = []
        self._escolha = None
        self._aplicado = {}         # campo -> valor que a faixa escreveu
        self._fotos = []
        self.caixa = None

        for var in (host.var_nome, host.var_tipo):
            var.trace_add("write", lambda *_: self.agendar())

        self.bind("<Destroy>", self._ao_destruir, add="+")
        self.after_idle(lambda: self.agendar(imediato=True))

    # ----- quando buscar -----

    def _tem_videos(self):
        return grupos_tem_videos(getattr(self.host, "grupos", []))

    def _campos_vazios(self):
        """Algum campo que a faixa preencheria está vazio (ou é dela)?"""
        h = self.host

        for campo, nome_var, _ in CAMPOS_TEXTO_AUTO:
            if campo in self._aplicado or not getattr(h, nome_var).get().strip():
                return True

        return (
            "sinopse" in self._aplicado or "capa" in self._aplicado
            or not h.texto_sinopse.get("1.0", tk.END).strip()
            or not h.capa_selecionada
        )

    def agendar(self, imediato=False):
        """Chamado quando nome, tipo ou arquivos mudam."""
        if self._escrevendo or not widget_existe(self):
            return

        if self._job_espera is not None:
            self.after_cancel(self._job_espera)

        self._job_espera = self.after(
            1 if imediato else ESPERA_BUSCA_TMDB_MS, self._talvez_buscar)

    def _talvez_buscar(self, forcar=False):
        self._job_espera = None
        nome = self.host.var_nome.get().strip()
        tipo = self.host.var_tipo.get().strip()
        tipo_busca = "" if "tipo" in self._aplicado else tipo
        chave = (normalizar_texto(nome), normalizar_texto(tipo_busca))

        if self._pausado_em is not None:
            if normalizar_texto(nome) == self._pausado_em:
                return

            self._pausado_em = None

        if not nome or not tipo_aceita_tmdb(tipo_busca, self._tem_videos()):
            if not self._aplicado:
                self._cancelar()
                self._esconder()

            return

        if not forcar and (chave == self._ultima_chave
                           or not self._campos_vazios()):
            return

        chaves = chaves_de_api(self.host.db)

        if not chaves.get(FONTE_TMDB):
            self._ultima_chave = chave
            self._mostrar_aviso(
                "Falta a chave do TMDB para buscar os dados sozinho "
                "(Dados → 🔑 Chave do TMDB).", tentar=False)
            return

        self._ultima_chave = chave
        self._cancelar()
        self._geracao += 1
        geracao, cancelamento = self._geracao, self._cancelamento
        self._mostrar_buscando(f"🔎 Buscando «{nome}» no TMDB…")

        def tarefa():
            try:
                opcoes, dados = busca_tmdb_automatica(
                    nome, tipo_busca, chaves, cancelamento)
                self._fila.put((geracao, "opcoes", (opcoes, dados)))
            except Exception as erro:
                self._fila.put((geracao, "erro", erro))

        threading.Thread(target=tarefa, daemon=True).start()
        self._agendar_fila()

    def _cancelar(self):
        self._cancelamento.set()
        self._cancelamento = threading.Event()
        self._geracao += 1

    def _agendar_fila(self):
        if self._job_fila is None and widget_existe(self):
            self._job_fila = self.after(120, self._ler_fila)

    def _ler_fila(self):
        self._job_fila = None

        if not widget_existe(self):
            return

        pendente = True

        while True:
            try:
                geracao, tipo_msg, conteudo = self._fila.get_nowait()
            except queue.Empty:
                break

            if geracao != self._geracao:
                continue

            pendente = False

            if tipo_msg == "opcoes":
                self._receber_opcoes(*conteudo)
            elif tipo_msg == "dados":
                self._aplicar(conteudo[0], conteudo[1])
            elif tipo_msg == "erro":
                self._receber_erro(conteudo)

        if pendente:
            self._agendar_fila()

    def _receber_opcoes(self, opcoes, dados):
        self._opcoes = opcoes

        if not opcoes:
            self._reverter()
            self._mostrar_aviso(
                f"Nada encontrado no TMDB para «{self.host.var_nome.get().strip()}».")
            return

        if dados is None:
            self._reverter()
            self._escolha = None
            self._mostrar_opcoes(
                "Não tive certeza", "Clique na capa certa para usar os dados.")
            return

        self._aplicar(0, dados)

    def _receber_erro(self, erro):
        if isinstance(erro, ErroFonte):
            texto = "Falta a chave do TMDB (Dados → 🔑 Chave do TMDB)."
        elif isinstance(erro, urllib.error.HTTPError) and erro.code in (401, 403):
            texto = "O TMDB recusou a chave (Dados → 🔑 Chave do TMDB)."
        else:
            texto = f"Não deu para buscar no TMDB: {mensagem_de_erro(erro)}"

        self._ultima_chave = None
        self._mostrar_aviso(texto)

    # ----- escolher outra capa -----

    def _escolher(self, indice):
        if indice == self._escolha or indice >= len(self._opcoes):
            return

        opcao = self._opcoes[indice]
        self._cancelar()
        geracao, chaves = self._geracao, chaves_de_api(self.host.db)
        tipo = "" if "tipo" in self._aplicado else self.host.var_tipo.get().strip()
        self._mostrar_buscando(f"Trazendo os dados de «{opcao['titulo']}»…")

        def tarefa():
            try:
                dados = detalhar_candidato(opcao, tipo, chaves)
                self._fila.put((geracao, "dados", (indice, dados)))
            except Exception as erro:
                self._fila.put((geracao, "erro", erro))

        threading.Thread(target=tarefa, daemon=True).start()
        self._agendar_fila()

    # ----- aplicar / desfazer -----

    def _valor_atual(self, campo):
        h = self.host

        if campo == "sinopse":
            return h.texto_sinopse.get("1.0", tk.END).strip()

        if campo == "capa":
            return h.capa_selecionada or ""

        if campo == "tipo":
            return h.var_tipo.get().strip()

        nome_var = next(n for c, n, _ in CAMPOS_TEXTO_AUTO if c == campo)
        return getattr(h, nome_var).get().strip()

    def _escrever(self, campo, valor):
        self._escrevendo = True

        try:
            h = self.host

            if campo == "sinopse":
                h.texto_sinopse.delete("1.0", tk.END)
                h.texto_sinopse.insert("1.0", valor)
            elif campo == "tipo":
                h.var_tipo.set(valor)
            else:
                nome_var = next(n for c, n, _ in CAMPOS_TEXTO_AUTO if c == campo)
                getattr(h, nome_var).set(valor)
        finally:
            self._escrevendo = False

    def _reverter(self, campos=None):
        """Limpa o que a faixa escreveu e o usuário ainda não mexeu."""
        for campo, valor in list(self._aplicado.items()):
            if campos is not None and campo not in campos:
                continue

            if self._valor_atual(campo) == valor:
                if campo == "capa":
                    self.host._definir_capa(None)
                else:
                    self._escrever(campo, "")

            del self._aplicado[campo]

    def _aplicar(self, indice, dados):
        self._reverter()
        self._escolha = indice
        h = self.host

        for campo, nome_var, limite in CAMPOS_TEXTO_AUTO:
            if dados.get(campo) and not getattr(h, nome_var).get().strip():
                valor = ", ".join(dados[campo][:limite])
                self._escrever(campo, valor)
                self._aplicado[campo] = valor

        sinopse = (dados.get("sinopse") or "").strip()

        if sinopse and not self._valor_atual("sinopse"):
            self._escrever("sinopse", sinopse)
            self._aplicado["sinopse"] = sinopse

        opcao = self._opcoes[indice] if indice < len(self._opcoes) else {}

        if opcao and not self._valor_atual("tipo"):
            tipo = tipo_do_resultado_tmdb(opcao)
            self._escrever("tipo", tipo)
            self._aplicado["tipo"] = tipo

        if dados.get("capa_bytes") and not h.capa_selecionada:
            try:
                h._gravar_capa(dados["capa_bytes"], dados.get("capa_ext", ".jpg"))
                self._aplicado["capa"] = h.capa_selecionada or ""
            except OSError:
                pass

        titulo = opcao.get("titulo") or dados.get("titulo", "")
        ano = f" · {opcao['ano']}" if opcao.get("ano") else ""
        pct = opcao.get("porcentagem")
        self._mostrar_opcoes(
            "✔ Dados do TMDB" + (f" · {pct}%" if pct else ""),
            f"{titulo}{ano}",
            "Não é esse? Clique em outra capa." if len(self._opcoes) > 1
            else ("Nada de novo: os campos já estavam preenchidos."
                  if not self._aplicado else ""))

    def _desfazer(self):
        self._cancelar()
        self._reverter()
        self._escolha = None
        self._pausado_em = normalizar_texto(self.host.var_nome.get().strip())
        self._mostrar_aviso(
            "Desfeito: os campos voltaram ao que eram. A busca volta se "
            "você mudar o nome.", tentar=False, cor_ok=True)

    def _outra_fonte(self):
        h = self.host
        auto = dict(self._aplicado)

        def atuais():
            # O que veio do TMDB conta como vazio: a revisão já vem marcada.
            valores = h._valores_atuais()

            for campo, valor in auto.items():
                if campo in valores and valores[campo] == valor:
                    valores[campo] = ""

            return valores

        def aplicar(campos, dados):
            for campo, marcado in campos.items():
                if marcado:
                    self._aplicado.pop(campo, None)

            h._aplicar_selecao_metadados(campos, dados)

        JanelaPesquisaMetadados(
            h, h.db, h.var_nome.get().strip(), h.var_tipo.get().strip(),
            atuais, aplicar)

    def tentar_de_novo(self):
        self._ultima_chave = None
        self._talvez_buscar(forcar=True)

    # ----- desenho -----

    def _nova_caixa(self, fundo, borda):
        if self.caixa is not None:
            self.caixa.destroy()

        self._fotos = []
        self.caixa = tk.Frame(self, bg=fundo, highlightthickness=1,
                              highlightbackground=borda, padx=px(8), pady=px(6))
        self.caixa.pack(fill="x", pady=(0, px(8)))
        return self.caixa

    def _botao(self, pai, texto, comando, fundo):
        return tk.Button(
            pai, text=texto, command=comando, bg="#2a2a2a", fg="white",
            activebackground="#3a3a3a", activeforeground="white",
            relief="flat", bd=0, padx=px(10), pady=px(3), cursor="hand2",
            font=("Segoe UI", 9), highlightthickness=0)

    def _esconder(self):
        if self.caixa is not None:
            self.caixa.destroy()
            self.caixa = None

    def _mostrar_buscando(self, texto):
        caixa = self._nova_caixa(self.FUNDO_OK, self.BORDA_OK)
        tk.Label(caixa, text=texto, bg=self.FUNDO_OK, fg="#cfcfcf",
                 font=("Segoe UI", 9)).pack(side="left")

    def _mostrar_aviso(self, texto, tentar=True, cor_ok=False):
        fundo = self.FUNDO_OK if cor_ok else self.FUNDO_AVISO
        caixa = self._nova_caixa(fundo, self.BORDA_OK if cor_ok else self.BORDA_AVISO)
        tk.Label(caixa, text=texto, bg=fundo,
                 fg="#cfcfcf" if cor_ok else self.AMARELO,
                 font=("Segoe UI", 9), wraplength=px(420), justify="left",
                 anchor="w").pack(side="left", fill="x", expand=True)
        self._botao(caixa, "Usar outra fonte", self._outra_fonte, fundo
                    ).pack(side="right", padx=(px(6), 0))

        if tentar:
            self._botao(caixa, "↻ Tentar de novo", self.tentar_de_novo, fundo
                        ).pack(side="right")

    def _mostrar_opcoes(self, titulo, linha, dica=""):
        caixa = self._nova_caixa(self.FUNDO_OK, self.BORDA_OK)
        capas = tk.Frame(caixa, bg=self.FUNDO_OK)
        capas.pack(side="left", padx=(0, px(10)))

        for i, opcao in enumerate(self._opcoes):
            escolhida = i == self._escolha
            largura, altura = (px(48), px(70)) if escolhida else (px(40), px(58))
            canvas = tk.Canvas(
                capas, width=largura, height=altura, bg="#222222",
                highlightthickness=2, cursor="hand2",
                highlightbackground=self.VERDE if escolhida else self.FUNDO_OK)
            canvas.pack(side="left", padx=(0, px(4)), anchor="s")
            foto = None

            if PIL_DISPONIVEL and opcao.get("miniatura"):
                try:
                    with Image.open(io.BytesIO(opcao["miniatura"])) as im:
                        foto = ImageTk.PhotoImage(
                            enquadrar_capa_auto(im, (largura, altura)))
                except Exception:
                    foto = None

            if foto is not None:
                canvas.create_image(0, 0, image=foto, anchor="nw")
                self._fotos.append(foto)
            else:
                canvas.create_text(
                    largura // 2, altura // 2, width=largura - 4,
                    text=opcao.get("titulo", "")[:24], fill="#cfcfcf",
                    font=("Segoe UI", 7))

            ano = f" ({opcao['ano']})" if opcao.get("ano") else ""
            canvas.bind("<Button-1>", lambda e, i=i: self._escolher(i))
            dica_texto = f"{opcao.get('titulo', '')}{ano} · {opcao.get('porcentagem', '')}%"
            canvas.bind("<Enter>", lambda e, t=dica_texto: self._dica.configure(text=t))
            canvas.bind("<Leave>", lambda e: self._dica.configure(text=self._dica_padrao))

        texto = tk.Frame(caixa, bg=self.FUNDO_OK)
        texto.pack(side="left", fill="x", expand=True)
        tk.Label(texto, text=titulo, bg=self.FUNDO_OK, fg=self.VERDE,
                 font=("Segoe UI", 9, "bold")).pack(anchor="w")
        tk.Label(texto, text=linha, bg=self.FUNDO_OK, fg="#e8e8e8",
                 font=("Segoe UI", 9), wraplength=px(380), justify="left"
                 ).pack(anchor="w")
        self._dica_padrao = dica
        self._dica = tk.Label(texto, text=dica, bg=self.FUNDO_OK, fg="#9a9a9a",
                              font=("Segoe UI", 8))
        self._dica.pack(anchor="w")
        botoes = tk.Frame(texto, bg=self.FUNDO_OK)
        botoes.pack(anchor="w", pady=(px(4), 0))
        self._botao(botoes, "Usar outra fonte", self._outra_fonte, self.FUNDO_OK
                    ).pack(side="left", padx=(0, px(6)))

        if self._aplicado:
            self._botao(botoes, "Desfazer", self._desfazer, self.FUNDO_OK
                        ).pack(side="left")

    def _ao_destruir(self, event):
        if event.widget is self:
            self._cancelamento.set()


class JanelaCadastro(tk.Toplevel):
    def __init__(
        self, master, db, on_salvar, item=None,
        grupos_iniciais=None, nome_inicial="", abrir_existente=None
    ):
        super().__init__(master)

        self.db = db
        self.on_salvar = on_salvar
        self.abrir_existente = abrir_existente
        self.item = item
        self.capa_selecionada = item[3] if item else None
        self.grupos = decodificar_grupos(item[2]) if item else []
        self.grupos = self.grupos or [[None, []]]

        if grupos_iniciais:
            self.grupos, _, _ = mesclar_grupos(self.grupos, grupos_iniciais)
            self.grupos = self.grupos or [[None, []]]

        self.grupo_selecionado_idx = 0
        self._capas_pendentes = set()
        self._salvo = False
        self._estado_inicial = None
        self._importacao_inicial = bool(grupos_iniciais or nome_inicial)

        # Busca automática (thread de rede + fila lida pelo Tk)
        self._somente_sinopse = False
        self._fila_auto = queue.Queue()
        self._preenchendo = False
        self._escolhendo = False
        self._job_auto = None

        self.title("Editar Item" if item else "Adicionar Item")
        self.geometry(px_geo("720x650"))
        self.minsize(px(500), px(350))
        self.resizable(True, True)

        instalar_roda_local(self)
        self.bind("<Destroy>", self._ao_destruir, add="+")

        self.canvas_externo = tk.Canvas(self, highlightthickness=0)
        self.canvas_externo._rolagem_vertical = True

        scrollbar = ttk.Scrollbar(
            self, orient="vertical", command=self.canvas_externo.yview
        )
        self.canvas_externo.configure(yscrollcommand=scrollbar.set)

        scrollbar.pack(side="right", fill="y")
        self.canvas_externo.pack(side="left", fill="both", expand=True)

        self.form = ttk.Frame(self.canvas_externo, padding=15)
        janela_id = self.canvas_externo.create_window(
            (0, 0), window=self.form, anchor="nw"
        )

        vincular_layout_scroll(self.canvas_externo, self.form, janela_id)

        extras = self.db.obter_extras(item[0]) if item else {}

        self.var_nome = tk.StringVar(value=item[1] if item else nome_inicial)
        # Faixa do TMDB: aparece sozinha no topo quando há o que mostrar.
        self._quadro_faixa_tmdb = ttk.Frame(self.form)
        self._quadro_faixa_tmdb.pack(fill="x")
        self._campo("Nome de exibição (ex: Bíblia):", self.var_nome)

        ttk.Label(
            self.form,
            text="O que é? (define também a linha da biblioteca: "
                 "Filmes, Séries, Animes, Livros...):"
        ).pack(anchor="w")

        self.var_tipo = tk.StringVar(value=extras.get("tipo", ""))
        self.combo_tipo = ttk.Combobox(
            self.form, textvariable=self.var_tipo,
            values=self._tipos_sugeridos()
        )
        self.combo_tipo.pack(fill="x", pady=(0, 6))

        # A roda do mouse sobre o combobox trocaria o valor sem querer.
        for evento in ("<MouseWheel>", "<Button-4>", "<Button-5>"):
            self.combo_tipo.bind(evento, self._repassar_roda)

        self._montar_botoes_tipo()

        linha_auto = ttk.Frame(self.form)
        linha_auto.pack(fill="x", pady=(0, 10))

        self.btn_preencher = ttk.Button(
            linha_auto, text="✨ Preencher tudo",
            command=self._preencher_tudo
        )
        self.btn_preencher.pack(side="left")

        ttk.Button(
            linha_auto, text="🔎 Pesquisar metadados...",
            command=self._pesquisar_metadados
        ).pack(side="left", padx=(6, 0))

        # Só aparece durante a busca (cancelar) ou depois de uma falha
        # (tentar novamente); só o controle afetado fica desabilitado.
        self.btn_auto_extra = ttk.Button(
            linha_auto, text="Cancelar busca", command=self._cancelar_busca
        )
        self._indicador = IndicadorOcupado(
            self, lambda t: self._rotulo_status().configure(
                text=t, foreground="gray"),
            limite_s=LIMITE_BUSCA_AUTO_S, ao_estourar=self._busca_demorou)

        self.lbl_status_tudo = ttk.Label(
            linha_auto,
            text=(
                "Busca sinopse, capa, gêneros, participantes (máx. "
                f"{MAX_PARTICIPANTES_AUTO}), diretor, estúdio e palavras-chave. "
                "Você revisa "
                "antes: nada é sobrescrito sem confirmação."
            ),
            foreground="gray", wraplength=px(480), justify="left"
        )
        self.lbl_status_tudo.pack(side="left", padx=10)

        ttk.Label(
            self.form, text="Imagem de capa (miniatura):"
        ).pack(anchor="w")

        frame_capa = ttk.Frame(self.form)
        frame_capa.pack(fill="x", pady=(0, 10))

        self.lbl_previa_capa = criar_previa_capa(frame_capa, TAM_PREVIA_FORM)
        self.lbl_previa_capa.caixa.pack(side="left", padx=(0, 12))

        self.lbl_capa_nome = ttk.Label(
            frame_capa,
            text=(
                os.path.basename(self.capa_selecionada)
                if self.capa_selecionada
                else "Nenhuma imagem selecionada"
            ),
            foreground="gray"
        )
        self.lbl_capa_nome.pack(side="left", fill="x", expand=True)
        mostrar_previa(
            self.lbl_previa_capa, self.capa_selecionada, TAM_PREVIA_FORM,
            vazio="(sem capa)")

        ttk.Button(
            frame_capa, text="Escolher imagem...",
            command=self._escolher_capa
        ).pack(side="right")

        self.var_palavras = tk.StringVar(value=item[4] if item else "")
        self._campo(
            "Palavras-chave (separadas por vírgula):",
            self.var_palavras,
            self.db.palavras_chave_existentes()
        )

        self.var_generos = tk.StringVar(value=item[5] if item else "")
        self._campo(
            "Gêneros (separados por vírgula):",
            self.var_generos,
            self.db.generos_existentes()
        )

        self.var_participantes = tk.StringVar(
            value=extras.get("participantes", "")
        )
        self._campo(
            "Participantes (separados por vírgula):",
            self.var_participantes,
            self.db.participantes_existentes()
        )

        self.var_diretor = tk.StringVar(value=extras.get("diretor", ""))
        self._campo(
            "Diretor (em livros: autor; em álbuns: produtor):",
            self.var_diretor,
            self.db.diretores_existentes()
        )

        self.var_estudio = tk.StringVar(value=extras.get("estudio", ""))
        self._campo(
            "Estúdio (em livros: editora; em álbuns: gravadora):",
            self.var_estudio,
            self.db.estudios_existentes()
        )

        linha_sinopse = ttk.Frame(self.form)
        linha_sinopse.pack(fill="x", pady=(10, 0))

        ttk.Label(linha_sinopse, text="Sinopse:").pack(side="left")

        self.btn_buscar_sinopse = ttk.Button(
            linha_sinopse,
            text="🔎 Buscar sinopse automaticamente",
            command=lambda: self._preencher_tudo(somente_sinopse=True)
        )
        self.btn_buscar_sinopse.pack(side="left", padx=10)

        self.lbl_status_sinopse = ttk.Label(
            self.form, text="", foreground="gray", wraplength=px(650)
        )
        self.lbl_status_sinopse.pack(anchor="w", pady=(4, 0))

        self.texto_sinopse = tk.Text(self.form, height=6, wrap="word")
        self.texto_sinopse.pack(fill="x", pady=(4, 10))

        if item:
            self.texto_sinopse.insert(
                "1.0", extras.get("sinopse", "")
            )

        ttk.Separator(
            self.form, orient="horizontal"
        ).pack(fill="x", pady=10)

        ttk.Label(
            self.form,
            text="Pastas/grupos (opcional):",
            font=("Segoe UI", 9, "bold")
        ).pack(anchor="w")

        frame_grupo = ttk.Frame(self.form)
        frame_grupo.pack(fill="x", pady=5)

        self.var_nome_grupo = tk.StringVar()
        ttk.Entry(
            frame_grupo, textvariable=self.var_nome_grupo
        ).pack(side="left", fill="x", expand=True, padx=(0, 5))

        ttk.Button(
            frame_grupo, text="📁 Criar Pasta",
            command=self._adicionar_grupo
        ).pack(side="left")

        ttk.Button(
            frame_grupo, text="🗑️ Remover Pasta",
            command=self._remover_grupo
        ).pack(side="left", padx=5)

        ttk.Button(
            frame_grupo, text="📂 Importar pasta...",
            command=self._importar_pasta
        ).pack(side="left")

        self.listbox_grupos = tk.Listbox(
            self.form, height=4, exportselection=False
        )
        self.listbox_grupos.pack(fill="x", pady=(0, 10))
        self.listbox_grupos.bind(
            "<<ListboxSelect>>", self._ao_selecionar_grupo
        )

        self.lbl_grupo_atual = ttk.Label(
            self.form, text="", font=("Segoe UI", 9, "bold")
        )
        self.lbl_grupo_atual.pack(anchor="w", pady=(5, 2))

        frame_novo = ttk.Frame(self.form)
        frame_novo.pack(fill="x", pady=5)
        frame_novo.columnconfigure(1, weight=1)

        self.var_rotulo = tk.StringVar()
        self.var_caminho_novo = tk.StringVar()

        ttk.Label(frame_novo, text="Rótulo:").grid(
            row=0, column=0, sticky="w"
        )
        ttk.Entry(
            frame_novo, textvariable=self.var_rotulo
        ).grid(row=0, column=1, columnspan=3, sticky="ew", padx=5, pady=3)

        ttk.Label(frame_novo, text="Caminho:").grid(
            row=1, column=0, sticky="w"
        )
        ttk.Entry(
            frame_novo, textvariable=self.var_caminho_novo
        ).grid(row=1, column=1, sticky="ew", padx=5, pady=3)

        ttk.Button(
            frame_novo, text="...",
            command=self._escolher_arquivo_novo, width=3
        ).grid(row=1, column=2, padx=3)

        ttk.Button(
            frame_novo, text="➕ Adicionar",
            command=self._adicionar_arquivo
        ).grid(row=1, column=3, padx=3)

        frame_lista = ttk.Frame(self.form)
        frame_lista.pack(fill="both", expand=True, pady=(5, 10))

        self.listbox = tk.Listbox(
            frame_lista, height=8, exportselection=False
        )
        self.listbox.pack(side="left", fill="both", expand=True)

        vsb = ttk.Scrollbar(
            frame_lista, orient="vertical", command=self.listbox.yview
        )
        self.listbox.configure(yscrollcommand=vsb.set)
        vsb.pack(side="right", fill="y")

        ttk.Button(
            self.form, text="🗑️ Remover arquivo selecionado",
            command=self._remover_arquivo
        ).pack(anchor="w", pady=(0, 10))

        botoes_finais = ttk.Frame(self.form)
        botoes_finais.pack(pady=5)
        ttk.Button(
            botoes_finais, text="💾 Salvar Item", command=self._salvar
        ).pack(side="left", padx=4)
        ttk.Button(
            botoes_finais, text="Cancelar", command=self._tentar_fechar
        ).pack(side="left", padx=4)

        self._atualizar_listbox_grupos()
        self._selecionar_grupo(0)
        self._atualizar_rotulo_capa()
        self.protocol("WM_DELETE_WINDOW", self._tentar_fechar)
        self.bind("<Escape>", lambda e: self._tentar_fechar())
        self._estado_inicial = (
            None if self._importacao_inicial else self._estado_formulario()
        )
        self.faixa_tmdb = FaixaTmdb(self._quadro_faixa_tmdb, self)
        self.faixa_tmdb.pack(fill="x")

    def _estado_formulario(self):
        return (
            self.var_nome.get().strip(), self.var_palavras.get().strip(),
            self.var_generos.get().strip(),
            self.var_participantes.get().strip(),
            self.var_tipo.get().strip(),
            self.var_diretor.get().strip(), self.var_estudio.get().strip(),
            self.texto_sinopse.get("1.0", tk.END).strip(),
            self.capa_selecionada or "", codificar_grupos(self.grupos),
        )

    def tem_alteracoes(self):
        if self._salvo:
            return False

        if self._estado_inicial is None:
            # Item novo: só conta se algo foi preenchido.
            vazio = ("", "", "", "", "", "", "", "", "", "", codificar_grupos([[None, []]]))
            return self._estado_formulario() != vazio

        return self._estado_formulario() != self._estado_inicial

    def _tentar_fechar(self):
        """Fechar com alterações pendentes: Salvar / Descartar / Continuar."""
        if self._preenchendo:
            if not messagebox.askyesno(
                "Busca em andamento",
                "Há uma busca em andamento. Fechar mesmo assim?", parent=self
            ):
                return

        if self.tem_alteracoes():
            resposta = messagebox.askyesnocancel(
                "Alterações não salvas",
                "Há alterações não salvas.\n\n"
                "Sim = Salvar · Não = Descartar · Cancelar = Continuar editando",
                parent=self
            )

            if resposta is None:
                return

            if resposta:
                self._salvar()
                return

            notificar("Alterações descartadas.", "info", chave="descartadas")

        self.destroy()

    def _campo(self, titulo, variavel, tags=None):
        ttk.Label(self.form, text=titulo).pack(anchor="w", pady=(5, 0))
        ttk.Entry(
            self.form, textvariable=variavel
        ).pack(fill="x", pady=(0, 5))

        if tags:
            self._montar_sugestoes(tags, variavel)

    def _montar_sugestoes(self, tags, variavel):
        wrapper = ttk.Frame(self.form)
        wrapper.pack(fill="x", pady=(2, 8))

        ttk.Label(
            wrapper, text="Já usadas:", foreground="gray"
        ).pack(anchor="w")

        area = ttk.Frame(wrapper)
        area.pack(fill="x")

        canvas = tk.Canvas(area, height=px(90), highlightthickness=0)
        canvas._rolagem_vertical = True

        scrollbar = ttk.Scrollbar(
            area, orient="vertical", command=canvas.yview
        )
        canvas.configure(yscrollcommand=scrollbar.set)

        scrollbar.pack(side="right", fill="y")
        canvas.pack(side="left", fill="both", expand=True)

        grid_frame = ttk.Frame(canvas)
        janela_id = canvas.create_window(
            (0, 0), window=grid_frame, anchor="nw"
        )
        vincular_layout_scroll(canvas, grid_frame, janela_id)

        def adicionar_tag(tag):
            partes = partes_tags(variavel.get())

            if tag.casefold() not in {p.casefold() for p in partes}:
                partes.append(tag)

            variavel.set(", ".join(partes))

        for idx, tag in enumerate(tags):
            ttk.Button(
                grid_frame, text=tag,
                command=lambda t=tag: adicionar_tag(t)
            ).grid(
                row=idx // 3, column=idx % 3,
                padx=2, pady=2, sticky="ew"
            )

        for coluna in range(3):
            grid_frame.columnconfigure(coluna, weight=1, uniform="tags")

    def _ao_destruir(self, event):
        if event.widget is self:
            cancelar_job(self, self._job_auto)
            self._job_auto = None

            # Capas criadas nesta janela e não salvas não ficam órfãs.
            for caminho in list(self._capas_pendentes):
                if not (self._salvo and caminho == self.capa_selecionada):
                    try:
                        os.remove(caminho)
                    except OSError:
                        pass

            self._capas_pendentes.clear()

    def _nome_exibicao_grupo(self, nome):
        return nome or SEM_PASTA_LABEL

    def _importar_pasta(self):
        """Importa uma pasta inteira para ESTE cadastro (sem salvar ainda)."""
        JanelaImportarPasta(
            self, self.db, self._receber_importacao,
            grupos_atuais=self.grupos, texto_botao="Adicionar ao cadastro"
        )

    def _receber_importacao(self, grupos, nome_sugerido, raiz):
        self.grupos, adicionados, ignorados = mesclar_grupos(
            self.grupos, grupos
        )
        self.grupos = self.grupos or [[None, []]]

        if not self.var_nome.get().strip() and nome_sugerido:
            self.var_nome.set(nome_sugerido)

        self._atualizar_listbox_grupos()
        self._selecionar_grupo(0)
        mensagem = f"{adicionados} arquivo(s) adicionados ao cadastro."

        if ignorados:
            mensagem += f"\n{len(ignorados)} já estavam neste item e foram ignorados."

        messagebox.showinfo(
            "Importação", mensagem + "\nClique em «Salvar Item» para gravar.",
            parent=self
        )

    def _atualizar_listbox_grupos(self):
        self.listbox_grupos.delete(0, tk.END)

        for nome, arquivos in self.grupos:
            self.listbox_grupos.insert(
                tk.END,
                f"{self._nome_exibicao_grupo(nome)}  "
                f"({len(arquivos)} arquivo(s))"
            )

    def _ao_selecionar_grupo(self, event=None):
        selecionados = self.listbox_grupos.curselection()

        if selecionados:
            self._selecionar_grupo(selecionados[0])

    def _selecionar_grupo(self, idx):
        idx = max(0, min(idx, len(self.grupos) - 1))
        self.grupo_selecionado_idx = idx

        self.listbox_grupos.selection_clear(0, tk.END)
        self.listbox_grupos.selection_set(idx)

        self.lbl_grupo_atual.configure(
            text="Arquivos em: "
            + self._nome_exibicao_grupo(self.grupos[idx][0])
        )

        self._atualizar_listbox_arquivos()

    def _adicionar_grupo(self):
        nome = self.var_nome_grupo.get().strip()

        if not nome:
            messagebox.showwarning(
                "Aviso", "Digite um nome para a pasta.", parent=self
            )
            return

        self.grupos.append([nome, []])
        self.var_nome_grupo.set("")
        self._atualizar_listbox_grupos()
        self._selecionar_grupo(len(self.grupos) - 1)

    def _remover_grupo(self):
        if len(self.grupos) <= 1:
            messagebox.showwarning(
                "Aviso",
                "É preciso manter pelo menos uma pasta/lista de arquivos.",
                parent=self
            )
            return

        idx = self.grupo_selecionado_idx
        nome, arquivos = self.grupos[idx]

        if arquivos and not messagebox.askyesno(
            "Confirmar",
            f"A pasta '{self._nome_exibicao_grupo(nome)}' tem "
            f"{len(arquivos)} arquivo(s). Remover mesmo assim?",
            parent=self
        ):
            return

        del self.grupos[idx]
        self._atualizar_listbox_grupos()
        self._selecionar_grupo(max(0, idx - 1))

    def _escolher_arquivo_novo(self):
        caminhos = list(filedialog.askopenfilenames(
            title="Selecione um ou mais arquivos (episódios)",
            parent=self
        ))

        if not caminhos:
            pasta = filedialog.askdirectory(
                title="Ou selecione uma pasta", parent=self
            )

            if pasta:
                self.var_caminho_novo.set(pasta)

                if not self.var_rotulo.get().strip():
                    numero = len(self.grupos[self.grupo_selecionado_idx][1]) + 1
                    self.var_rotulo.set(
                        f"{numero} - {os.path.basename(pasta)}"
                    )
            return

        arquivos = self.grupos[self.grupo_selecionado_idx][1]
        numero = len(arquivos) + 1

        if len(caminhos) == 1:
            caminho = caminhos[0]
            self.var_caminho_novo.set(caminho)

            if not self.var_rotulo.get().strip():
                nome = os.path.splitext(os.path.basename(caminho))[0]
                self.var_rotulo.set(f"Episódio {numero:02d} - {nome}")
            return

        existentes = {c for _, c in arquivos}
        adicionados = 0

        for caminho in caminhos:
            if caminho in existentes:
                continue

            arquivos.append((f"Episódio {numero:02d}", caminho))
            existentes.add(caminho)
            numero += 1
            adicionados += 1

        self.var_rotulo.set("")
        self.var_caminho_novo.set("")
        self._atualizar_listbox_grupos()
        self._selecionar_grupo(self.grupo_selecionado_idx)

        mensagem = (
            f"{adicionados} episódio(s) adicionado(s) ao grupo atual."
            if adicionados
            else "Todos os arquivos selecionados já estavam neste grupo."
        )
        messagebox.showinfo("Episódios", mensagem, parent=self)

    def _adicionar_arquivo(self):
        rotulo = self.var_rotulo.get().strip()
        caminho = self.var_caminho_novo.get().strip()

        if not caminho:
            messagebox.showwarning(
                "Aviso",
                "Escolha um caminho de arquivo antes de adicionar.",
                parent=self
            )
            return

        if SEPARADOR_LISTA in caminho or SEPARADOR_ARQ in rotulo:
            messagebox.showwarning(
                "Aviso", "O rótulo/caminho contém um separador reservado.",
                parent=self
            )
            return

        arquivos = self.grupos[self.grupo_selecionado_idx][1]

        if any(c == caminho for _, c in arquivos):
            messagebox.showinfo(
                "Aviso", "Este caminho já está neste grupo.", parent=self
            )
            return

        if not self._confirmar_caminho_novo(caminho):
            return

        rotulo = rotulo or f"{len(arquivos) + 1} - {os.path.basename(caminho)}"
        arquivos.append((rotulo, caminho))

        self.var_rotulo.set("")
        self.var_caminho_novo.set("")
        self._atualizar_listbox_grupos()
        self._selecionar_grupo(self.grupo_selecionado_idx)

    def _confirmar_caminho_novo(self, caminho):
        """
        Avisa se o arquivo já está neste item (em outro grupo) ou em outro
        item. A comparação respeita o sistema (maiúsculas no Windows etc.).
        """
        try:
            chave = normalizar_caminho_local(caminho)
        except (OSError, ValueError, RuntimeError):
            return True

        for nome_grupo, arquivos in self.grupos:
            for _, existente in arquivos:
                try:
                    igual = normalizar_caminho_local(existente) == chave
                except (OSError, ValueError, RuntimeError):
                    igual = False

                if igual:
                    return messagebox.askyesno(
                        "Arquivo repetido",
                        "Este arquivo já está neste item"
                        + (f" (grupo «{nome_grupo}»)" if nome_grupo else "")
                        + ". Adicionar mesmo assim?", parent=self)

        dono = self.db.mapa_caminhos().get(chave)

        if dono and dono[0] != (self.item[0] if self.item else None):
            return messagebox.askyesno(
                "Arquivo já cadastrado",
                f"Este arquivo já está cadastrado em «{dono[1]}». "
                "Adicionar mesmo assim?", parent=self)

        return True

    def _remover_arquivo(self):
        selecionados = self.listbox.curselection()

        if not selecionados:
            return

        arquivos = self.grupos[self.grupo_selecionado_idx][1]
        del arquivos[selecionados[0]]
        self._atualizar_listbox_grupos()
        self._selecionar_grupo(self.grupo_selecionado_idx)

    def _atualizar_listbox_arquivos(self):
        self.listbox.delete(0, tk.END)

        for rotulo, caminho in self.grupos[self.grupo_selecionado_idx][1]:
            self.listbox.insert(tk.END, f"{rotulo}  →  {caminho}")

        faixa = getattr(self, "faixa_tmdb", None)

        if faixa is not None:
            faixa.agendar()

    def _escolher_capa(self):
        JanelaSeletorCapa(
            self, self.capa_selecionada,
            self.var_nome.get().strip() or "item", self._definir_capa
        )

    def _definir_capa(self, caminho):
        """
        Troca a capa do formulário. A capa ANTIGA (do banco) só é apagada
        depois de salvar; capas novas ainda não salvas e substituídas são
        descartadas na hora.
        """
        anterior = self.capa_selecionada

        if anterior and anterior in self._capas_pendentes and anterior != caminho:
            try:
                os.remove(anterior)
            except OSError:
                pass

            self._capas_pendentes.discard(anterior)

        self.capa_selecionada = caminho or None

        if caminho:
            self._capas_pendentes.add(caminho)
            notificar("Capa atualizada.", "ok", chave="capa")

        self._atualizar_rotulo_capa()

    def _atualizar_rotulo_capa(self):
        diag = diagnosticar_capa(self.capa_selecionada)
        texto, cor = {
            "sem_capa": ("(nenhuma imagem selecionada)", "gray"),
            "ausente": ("⚠ arquivo da capa não encontrado", "#b00020"),
            "invalida": ("⚠ imagem inválida", "#b00020"),
        }.get(diag, (os.path.basename(self.capa_selecionada or ""), "black"))
        self.lbl_capa_nome.configure(text=texto, foreground=cor)
        mostrar_previa(
            self.lbl_previa_capa, self.capa_selecionada, TAM_PREVIA_FORM,
            vazio="(sem capa)")

    # ----- Preencher tudo -----

    def _tipos_sugeridos(self):
        """Tipos já usados (mais frequentes primeiro) e depois os padrão."""
        vistos = {}

        for tipo in self.db.tipos_mais_usados() + list(TIPOS_SUGERIDOS):
            vistos.setdefault(tipo.casefold(), tipo)

        return list(vistos.values())

    def _montar_botoes_tipo(self):
        """
        Um botão por tipo já usado: um clique preenche o campo "O que é?".
        Na primeira vez, quando ainda não há nenhum, mostra os padrão.
        """
        usados = self.db.tipos_mais_usados()
        tipos = (usados or list(TIPOS_SUGERIDOS))[:MAX_BOTOES_TIPO]

        quadro = ttk.Frame(self.form)
        quadro.pack(fill="x", pady=(0, 6))

        ttk.Label(
            quadro,
            text="Já usados:" if usados else "Sugestões:",
            foreground="gray"
        ).pack(anchor="w")

        grade = ttk.Frame(quadro)
        grade.pack(fill="x")

        for indice, tipo in enumerate(tipos):
            ttk.Button(
                grade, text=tipo,
                command=lambda t=tipo: self.var_tipo.set(t)
            ).grid(
                row=indice // COLUNAS_BOTOES_TIPO,
                column=indice % COLUNAS_BOTOES_TIPO,
                padx=2, pady=2, sticky="ew"
            )

        for coluna in range(COLUNAS_BOTOES_TIPO):
            grade.columnconfigure(coluna, weight=1, uniform="tipos")

    def _repassar_roda(self, event):
        """Rola o formulário em vez de trocar o valor do combobox."""
        numero = getattr(event, "num", None)
        delta = getattr(event, "delta", 0)

        if numero == 4:
            unidades = -3
        elif numero == 5:
            unidades = 3
        elif not delta:
            return "break"
        elif platform.system() == "Darwin":
            unidades = -int(delta)
        else:
            unidades = -int(delta / 120) or (-1 if delta > 0 else 1)

        self.canvas_externo.yview_scroll(unidades, "units")
        return "break"

    def _rotulo_status(self):
        """Cada botão mostra o resultado perto de si."""
        return (
            self.lbl_status_sinopse if self._somente_sinopse
            else self.lbl_status_tudo
        )

    def _definir_ocupado(self, ocupado, texto=None, cor="gray"):
        self._preenchendo = ocupado
        estado = "disabled" if ocupado else "normal"
        self.btn_preencher.configure(state=estado)
        self.btn_buscar_sinopse.configure(state=estado)

        if ocupado:
            self._indicador.iniciar(texto or "Buscando...")
            self.btn_auto_extra.configure(
                text="Cancelar busca", command=self._cancelar_busca)
            self.btn_auto_extra.pack(side="right", padx=(6, 0))
            return

        self._indicador.parar()

        if texto is not None:
            self._rotulo_status().configure(text=texto, foreground=cor)

        if cor in (COR_ERRO_BUSCA, COR_AVISO_BUSCA):
            self.btn_auto_extra.configure(
                text="↻ Tentar novamente", command=self._repetir_busca)
            self.btn_auto_extra.pack(side="right", padx=(6, 0))
        else:
            self.btn_auto_extra.pack_forget()

    def _cancelar_busca(self):
        # Fila nova: o que a thread antiga ainda enviar será ignorado.
        self._fila_auto = queue.Queue()
        self._escolhendo = False
        self._definir_ocupado(False, "Busca cancelada.")

    def _busca_demorou(self):
        self._fila_auto = queue.Queue()
        self._escolhendo = False
        self._definir_ocupado(
            False, "A busca demorou demais. Verifique a conexão.",
            COR_ERRO_BUSCA)

    def _repetir_busca(self):
        self.btn_auto_extra.pack_forget()
        self._preencher_tudo(self._somente_sinopse)

    def _preencher_tudo(self, somente_sinopse=False):
        nome = self.var_nome.get().strip()

        if not nome:
            messagebox.showwarning(
                "Aviso",
                "Preencha o nome antes de usar o preenchimento automático.",
                parent=self
            )
            return

        if self._preenchendo:
            return

        tipo = self.var_tipo.get().strip()
        self._somente_sinopse = somente_sinopse
        self._definir_ocupado(True, "Buscando...")
        fila = self._fila_auto

        chaves = chaves_de_api(self.db) if eh_tipo_anime(tipo) else {}
        self._chaves_auto = chaves

        def tarefa():
            try:
                candidatos = []

                # Anime: o TMDB tem a série com diretor e dubladores; a
                # Wikipédia quase sempre devolve a página do mangá.
                if chaves.get(FONTE_TMDB):
                    try:
                        candidatos = buscar_tmdb_pontuado(nome, tipo, chaves)
                    except Exception:
                        candidatos = []

                if not candidatos:
                    candidatos = buscar_candidatos(nome, tipo)

                if not candidatos:
                    fila.put(("vazio", None))
                    return

                escolhido = escolher_automatico(candidatos)

                if escolhido is None:
                    fila.put(("escolher", candidatos))
                    return

                fila.put((
                    "status",
                    f"Coletando dados de «{escolhido['titulo']}»..."
                ))
            except Exception as erro:
                fila.put(("erro", erro))
                return

            trabalho_coleta(fila, escolhido, tipo, somente_sinopse, chaves)

        threading.Thread(target=tarefa, daemon=True).start()
        self._agendar_verificacao_auto()

    def _agendar_verificacao_auto(self):
        if self._job_auto is None and widget_existe(self):
            self._job_auto = self.after(100, self._verificar_auto)

    def _verificar_auto(self):
        self._job_auto = None

        if not widget_existe(self):
            return

        while True:
            try:
                tipo_msg, conteudo = self._fila_auto.get_nowait()
            except queue.Empty:
                break

            if tipo_msg == "status":
                self._indicador.atualizar_texto(conteudo)
            elif tipo_msg == "dados":
                self._aplicar_dados(conteudo)
            elif tipo_msg == "vazio":
                self._definir_ocupado(
                    False,
                    "Nada encontrado. Confira o nome e o tipo, "
                    "ou preencha manualmente.",
                    COR_AVISO_BUSCA
                )
            elif tipo_msg == "erro":
                self._definir_ocupado(
                    False,
                    f"Falha na busca: {mensagem_de_erro(conteudo)}",
                    COR_ERRO_BUSCA
                )
            elif tipo_msg == "escolher":
                self._mostrar_escolha(conteudo)

        if self._preenchendo and not self._escolhendo:
            self._agendar_verificacao_auto()

    def _mostrar_escolha(self, candidatos):
        """Pergunta qual página é a certa quando a busca não tem certeza."""
        self._escolhendo = True
        self._indicador.parar()
        self.btn_auto_extra.pack_forget()
        self._rotulo_status().configure(
            text="Escolha o item correto na janela que abriu.",
            foreground="gray"
        )

        janela = tk.Toplevel(self)
        janela.title("Qual é o item correto?")
        janela.geometry(px_geo("640x280"))
        janela.transient(self)

        ttk.Label(
            janela,
            text="Não consegui ter certeza. Escolha o resultado correto:"
        ).pack(anchor="w", padx=10, pady=(10, 4))

        lista = tk.Listbox(janela, exportselection=False, activestyle="none")
        lista.pack(fill="both", expand=True, padx=10, pady=4)

        for cand in candidatos:
            ano = f" ({cand['ano']})" if cand.get("ano") else ""
            lista.insert(
                tk.END,
                f"{cand['titulo']}{ano} — {cand['descricao'] or 'sem descrição'}"
            )

        lista.selection_set(0)

        def usar(event=None):
            selecionado = lista.curselection()

            if not selecionado:
                return

            escolhido = candidatos[selecionado[0]]
            janela.destroy()
            self._continuar_com(escolhido)

        def cancelar():
            janela.destroy()
            self._escolhendo = False
            self._definir_ocupado(False, "Preenchimento cancelado.")

        lista.bind("<Double-Button-1>", usar)
        janela.protocol("WM_DELETE_WINDOW", cancelar)

        botoes = ttk.Frame(janela)
        botoes.pack(fill="x", padx=10, pady=(4, 10))
        ttk.Button(botoes, text="Usar este", command=usar).pack(side="right")
        ttk.Button(
            botoes, text="Cancelar", command=cancelar
        ).pack(side="right", padx=6)

    def _continuar_com(self, escolhido):
        self._escolhendo = False
        self._definir_ocupado(
            True, f"Coletando dados de «{escolhido['titulo']}»..."
        )

        threading.Thread(
            target=trabalho_coleta,
            args=(
                self._fila_auto, escolhido, self.var_tipo.get().strip(),
                self._somente_sinopse, getattr(self, "_chaves_auto", {})
            ),
            daemon=True
        ).start()
        self._agendar_verificacao_auto()

    def _gravar_capa(self, conteudo, ext):
        try:
            conteudo, ext = processar_capa(conteudo, MODO_CAPA_PREENCHER)
        except ValueError:
            pass  # grava como veio; a validação já ocorreu na busca

        self._definir_capa(gravar_capa_nova(
            conteudo, self.var_nome.get().strip() or "item", ext
        ))

    def _valores_atuais(self):
        return {
            "sinopse": self.texto_sinopse.get("1.0", tk.END).strip(),
            "generos": self.var_generos.get().strip(),
            "participantes": self.var_participantes.get().strip(),
            "diretor": self.var_diretor.get().strip(),
            "estudio": self.var_estudio.get().strip(),
            "palavras_chave": self.var_palavras.get().strip(),
            "capa": self.capa_selecionada or "",
        }

    def _aplicar_dados(self, dados):
        """
        Resultado da busca automática: abre a revisão. Nada é gravado nos
        campos sem o usuário marcar (campos já preenchidos vêm desmarcados).
        """
        if self._somente_sinopse:
            dados = dict(
                _dados_vazios(dados.get("titulo", "")),
                sinopse=dados.get("sinopse", ""), erros=dados.get("erros", [])
            )

        titulo = dados.get("titulo", "")
        linhas = comparar_metadados(self._valores_atuais(), dados)

        if not linhas:
            self._definir_ocupado(
                False,
                f"«{titulo}»: nenhum dado novo (o que veio já está no "
                "formulário, ou nada foi encontrado). Preencha manualmente.",
                COR_AVISO_BUSCA
            )
            return

        self._definir_ocupado(
            True, "Revise os dados encontrados na janela que abriu.", "gray"
        )
        JanelaRevisaoMetadados(
            self, self._valores_atuais(), dados,
            self._aplicar_selecao_metadados,
            ao_cancelar=lambda: self._definir_ocupado(
                False, "Nada foi aplicado.", "gray"
            )
        )

    def _aplicar_selecao_metadados(self, campos, dados):
        """Aplica só os campos que o usuário marcou na revisão."""
        aplicados = []

        if campos.get("sinopse") and dados.get("sinopse"):
            self.texto_sinopse.delete("1.0", tk.END)
            self.texto_sinopse.insert("1.0", dados["sinopse"])
            aplicados.append("sinopse")

        for campo, variavel, rotulo, limite in (
            ("generos", self.var_generos, "gêneros", MAX_GENEROS_AUTO),
            ("participantes", self.var_participantes, "participantes",
             MAX_PARTICIPANTES_AUTO),
            ("diretor", self.var_diretor, "diretor", MAX_DIRETORES_AUTO),
            ("estudio", self.var_estudio, "estúdio", MAX_ESTUDIOS_AUTO),
            ("palavras_chave", self.var_palavras, "palavras-chave",
             MAX_PALAVRAS_CHAVE_AUTO),
        ):
            if campos.get(campo) and dados.get(campo):
                variavel.set(", ".join(dados[campo][:limite]))
                aplicados.append(rotulo)

        if campos.get("capa") and dados.get("capa_bytes"):
            try:
                self._gravar_capa(
                    dados["capa_bytes"], dados.get("capa_ext", ".jpg")
                )
                aplicados.append("capa")
            except OSError as erro:
                messagebox.showerror(
                    "Capa", f"Não foi possível gravar a capa: {erro}",
                    parent=self
                )

        texto = (
            f"✔ «{dados.get('titulo', '')}»: aplicado {', '.join(aplicados)}. "
            "Revise antes de salvar." if aplicados else "Nada foi aplicado."
        )

        if widget_existe(self):
            self._definir_ocupado(
                False, texto, "#1a7f37" if aplicados else "gray"
            )

    def _pesquisar_metadados(self):
        JanelaPesquisaMetadados(
            self, self.db, self.var_nome.get().strip(),
            self.var_tipo.get().strip(), self._valores_atuais,
            self._aplicar_selecao_metadados
        )

    def _conferir_titulo_repetido(self, nome):
        """True se pode salvar. Título parecido: abrir o existente ou seguir."""
        return perguntar_titulo_repetido(
            self, self.db, nome, self.item, self.abrir_existente
        ) == "salvar"

    def _salvar(self):
        if self._preenchendo:
            messagebox.showinfo(
                "Aguarde",
                "A busca automática ainda está em andamento.",
                parent=self
            )
            return

        nome = self.var_nome.get().strip()

        if not nome:
            messagebox.showwarning(
                "Aviso", "Preencha o nome de exibição.", parent=self
            )
            return

        if not any(arquivos for _, arquivos in self.grupos):
            messagebox.showwarning(
                "Aviso", "Adicione pelo menos um arquivo.", parent=self
            )
            return

        if not self._conferir_titulo_repetido(nome):
            return

        dados = (
            nome,
            codificar_grupos(self.grupos),
            self.capa_selecionada,
            self.var_palavras.get().strip(),
            self.var_generos.get().strip(),
            self.var_participantes.get().strip(),
            self.var_tipo.get().strip(),
            self.texto_sinopse.get("1.0", tk.END).strip(),
            self.var_tipo.get().strip(),
            self.var_diretor.get().strip(),
            self.var_estudio.get().strip()
        )

        try:
            if self.item:
                self.db.atualizar(self.item[0], *dados)
            else:
                self.db.inserir(*dados)
        except sqlite3.Error as erro:
            messagebox.showerror(
                "Erro ao salvar", str(erro), parent=self
            )
            return

        self._salvo = True
        antiga = self.item[3] if self.item else None

        if antiga and antiga != self.capa_selecionada:
            descartar_capa_orfa(self.db, antiga)

        # Mantém callback sem argumentos, compatível com abrir_cadastro.
        callback = self.on_salvar
        self.destroy()
        callback()


class AssistenteCadastro(tk.Toplevel):
    """
    Cadastro guiado em 4 passos (alternativa ao formulário tradicional):
    1 Informações básicas · 2 Capa e metadados · 3 Arquivos e grupos ·
    4 Revisão e salvamento. Em modo de edição já vem preenchido.
    """

    PASSOS = (
        "Informações básicas", "Capa e metadados",
        "Arquivos e grupos", "Revisão e salvamento",
    )

    # Reaproveita, do formulário tradicional, a aplicação de metadados
    # (sempre com revisão) e o controle de capas ainda não salvas.
    _valores_atuais = JanelaCadastro._valores_atuais
    _aplicar_selecao_metadados = JanelaCadastro._aplicar_selecao_metadados
    _gravar_capa = JanelaCadastro._gravar_capa
    _definir_capa = JanelaCadastro._definir_capa

    def __init__(self, master, db, on_salvar, item=None, abrir_existente=None):
        super().__init__(master)
        configurar_tema_escuro(self)
        self.configure(bg=FUNDO_CARD)
        self.db, self.on_salvar, self.item = db, on_salvar, item
        self.abrir_existente = abrir_existente
        extras = db.obter_extras(item[0]) if item else {}
        self.capa_selecionada = item[3] if item else None
        self.grupos = decodificar_grupos(item[2]) if item else []
        self.grupos = self.grupos or [[None, []]]
        self._capas_pendentes = set()
        self._salvo = False
        self._passo = 0

        self.var_nome = tk.StringVar(value=item[1] if item else "")
        self.var_tipo = tk.StringVar(value=extras.get("tipo", ""))
        self.var_generos = tk.StringVar(value=item[5] if item else "")
        self.var_palavras = tk.StringVar(value=item[4] if item else "")
        self.var_participantes = tk.StringVar(value=extras.get("participantes", ""))
        self.var_diretor = tk.StringVar(value=extras.get("diretor", ""))
        self.var_estudio = tk.StringVar(value=extras.get("estudio", ""))
        self._sinopse_inicial = extras.get("sinopse", "")

        self.title("Cadastro guiado" + (" — editar" if item else ""))
        self.geometry(px_geo("820x640"))
        self.minsize(px(640), px(520))
        self.transient(master)
        self.protocol("WM_DELETE_WINDOW", self._tentar_fechar)
        self.bind("<Escape>", lambda e: self._tentar_fechar())

        topo = ttk.Frame(self, padding=(14, 12, 14, 0), style="Escuro.TFrame")
        topo.pack(fill="x")
        self.var_titulo_passo = tk.StringVar()
        ttk.Label(topo, textvariable=self.var_titulo_passo,
                  style="EscuroTitulo.TLabel").pack(anchor="w")
        self.barra = ttk.Progressbar(
            topo, maximum=len(self.PASSOS), style="Escuro.Horizontal.TProgressbar")
        self.barra.pack(fill="x", pady=(6, 0))
        self._quadro_faixa_tmdb = ttk.Frame(topo, style="Escuro.TFrame")
        self._quadro_faixa_tmdb.pack(fill="x", pady=(8, 0))

        self.area = ttk.Frame(self, padding=14, style="Escuro.TFrame")
        self.area.pack(fill="both", expand=True)

        rodape = ttk.Frame(self, padding=(14, 0, 14, 12), style="Escuro.TFrame")
        rodape.pack(fill="x")
        self.btn_cancelar = ttk.Button(
            rodape, text="Cancelar", style="Escuro.TButton",
            command=self._tentar_fechar)
        self.btn_cancelar.pack(side="left")
        self.btn_avancar = ttk.Button(
            rodape, text="Avançar ▸", style="Destaque.TButton",
            command=self._avancar)
        self.btn_avancar.pack(side="right")
        self.btn_voltar = ttk.Button(
            rodape, text="◂ Voltar", style="Escuro.TButton",
            command=self._voltar)
        self.btn_voltar.pack(side="right", padx=8)

        self.paginas = [self._montar_passo1(), self._montar_passo2(),
                        self._montar_passo3(), self._montar_passo4()]
        self.texto_sinopse.insert("1.0", self._sinopse_inicial)
        self._mostrar_passo(0)
        self._estado_inicial = self._estado()
        self.faixa_tmdb = FaixaTmdb(
            self._quadro_faixa_tmdb, self, estilo="Escuro.TFrame")
        self.faixa_tmdb.pack(fill="x")

    # ----- estado -----

    def _estado(self):
        return (
            self.var_nome.get().strip(), self.var_palavras.get().strip(),
            self.var_generos.get().strip(), self.var_participantes.get().strip(),
            self.var_tipo.get().strip(),
            self.var_diretor.get().strip(), self.var_estudio.get().strip(),
            self.texto_sinopse.get("1.0", tk.END).strip(),
            self.capa_selecionada or "", codificar_grupos(self.grupos),
        )

    def tem_alteracoes(self):
        return not self._salvo and self._estado() != self._estado_inicial

    def _definir_ocupado(self, ocupado, texto=None, cor="gray"):
        if texto is not None:
            self.var_status2.set(texto)

    def _atualizar_rotulo_capa(self):
        diag = diagnosticar_capa(self.capa_selecionada)
        self.var_capa.set({
            "sem_capa": "(sem capa)", "ausente": "⚠ arquivo não encontrado",
            "invalida": "⚠ imagem inválida",
        }.get(diag, os.path.basename(self.capa_selecionada or "")))
        self._desenhar_miniatura()

    # ----- passos -----

    def _campo(self, pai, linha, rotulo, variavel, largura=46):
        ttk.Label(pai, text=rotulo, style="Escuro.TLabel").grid(
            row=linha, column=0, sticky="w", pady=4, padx=(0, 10))
        entrada = ttk.Entry(pai, textvariable=variavel, style="Escuro.TEntry",
                            width=largura)
        entrada.grid(row=linha, column=1, sticky="ew", pady=4)
        return entrada

    def _montar_passo1(self):
        quadro = ttk.Frame(self.area, style="Escuro.TFrame")
        quadro.columnconfigure(1, weight=1)
        self.entry_nome = self._campo(quadro, 0, "Nome de exibição *", self.var_nome)
        ttk.Label(quadro, text="O que é? (define a linha)",
                  style="Escuro.TLabel").grid(
            row=1, column=0, sticky="w", pady=4)
        ttk.Combobox(
            quadro, textvariable=self.var_tipo, style="Escuro.TCombobox",
            values=list(dict.fromkeys(
                self.db.tipos_mais_usados() + list(TIPOS_SUGERIDOS)))
        ).grid(row=1, column=1, sticky="ew", pady=4)
        self._campo(quadro, 2, "Gêneros (separe por vírgula)", self.var_generos)
        self._campo(quadro, 3, "Palavras-chave", self.var_palavras)
        self._campo(quadro, 4, "Participantes", self.var_participantes)
        self._campo(quadro, 5, "Diretor / autor", self.var_diretor)
        self._campo(quadro, 6, "Estúdio / editora", self.var_estudio)
        ttk.Label(quadro, text="Sinopse", style="Escuro.TLabel").grid(
            row=7, column=0, sticky="nw", pady=4)
        self.texto_sinopse = tk.Text(
            quadro, height=6, wrap="word", bg="#1c1c1c", fg="white",
            insertbackground="white", relief="flat")
        self.texto_sinopse.grid(row=7, column=1, sticky="nsew", pady=4)
        quadro.rowconfigure(7, weight=1)
        return quadro

    def _montar_passo2(self):
        quadro = ttk.Frame(self.area, style="Escuro.TFrame")
        ttk.Label(
            quadro, style="EscuroCinza.TLabel", wraplength=px(720),
            text="Pesquise sinopse, gêneros, participantes e capa em fontes "
                 "online. Você revisa e escolhe o que aplicar — nada é "
                 "sobrescrito sem confirmação. Pode pular este passo."
        ).pack(anchor="w", pady=(0, 10))
        linha = ttk.Frame(quadro, style="Escuro.TFrame")
        linha.pack(fill="x")
        ttk.Button(linha, text="🔎 Pesquisar metadados...",
                   style="Destaque.TButton",
                   command=self._pesquisar_metadados).pack(side="left")
        ttk.Button(linha, text="Escolher / ajustar capa...",
                   style="Escuro.TButton",
                   command=self._escolher_capa).pack(side="left", padx=8)
        self.var_capa = tk.StringVar()
        self.lbl_miniatura = criar_previa_capa(quadro)
        self.lbl_miniatura.caixa.pack(pady=12, anchor="w")
        ttk.Label(quadro, textvariable=self.var_capa,
                  style="EscuroCinza.TLabel").pack(anchor="w")
        self.var_status2 = tk.StringVar()
        ttk.Label(quadro, textvariable=self.var_status2, style="Escuro.TLabel",
                  wraplength=px(720)).pack(anchor="w", pady=8)
        self._atualizar_rotulo_capa()
        return quadro

    def _desenhar_miniatura(self):
        rotulo = getattr(self, "lbl_miniatura", None)

        if rotulo is not None:
            mostrar_previa(rotulo, self.capa_selecionada, vazio="(sem capa)")

    def _escolher_capa(self):
        JanelaSeletorCapa(
            self, self.capa_selecionada,
            self.var_nome.get().strip() or "item", self._definir_capa)

    def _pesquisar_metadados(self):
        JanelaPesquisaMetadados(
            self, self.db, self.var_nome.get().strip(),
            self.var_tipo.get().strip(), self._valores_atuais,
            self._aplicar_selecao_metadados)

    def _montar_passo3(self):
        quadro = ttk.Frame(self.area, style="Escuro.TFrame")
        ttk.Label(
            quadro, style="EscuroCinza.TLabel", wraplength=px(720),
            text="Adicione os arquivos do item. Importe uma pasta inteira "
                 "(com prévia e detecção de episódios) ou escolha arquivos "
                 "avulsos. Os arquivos originais nunca são alterados."
        ).pack(anchor="w", pady=(0, 8))
        linha = ttk.Frame(quadro, style="Escuro.TFrame")
        linha.pack(fill="x")

        for texto, comando in (
            ("📂 Importar pasta...", self._importar_pasta),
            ("Adicionar arquivos...", self._adicionar_arquivos),
            ("Novo grupo...", self._novo_grupo),
            ("Remover selecionados", self._remover),
        ):
            ttk.Button(linha, text=texto, style="Escuro.TButton",
                       command=comando).pack(side="left", padx=(0, 6))

        area = ttk.Frame(quadro, style="Escuro.TFrame")
        area.pack(fill="both", expand=True, pady=8)
        area.rowconfigure(0, weight=1)
        area.columnconfigure(0, weight=1)
        self.arvore = ttk.Treeview(area, columns=("caminho",),
                                   style="Escuro.Treeview", selectmode="extended")
        self.arvore.heading("#0", text="Grupo / rótulo")
        self.arvore.heading("caminho", text="Caminho")
        self.arvore.column("#0", width=px(300))
        self.arvore.column("caminho", width=px(420))
        self.arvore.grid(row=0, column=0, sticky="nsew")
        vs = ttk.Scrollbar(area, orient="vertical", command=self.arvore.yview)
        vs.grid(row=0, column=1, sticky="ns")
        self.arvore.configure(yscrollcommand=vs.set)
        self.var_contagem = tk.StringVar()
        ttk.Label(quadro, textvariable=self.var_contagem,
                  style="EscuroCinza.TLabel").pack(anchor="w")
        return quadro

    def _redesenhar_arquivos(self):
        self.arvore.delete(*self.arvore.get_children())

        for gi, (nome, arquivos) in enumerate(self.grupos):
            self.arvore.insert("", "end", iid=f"g{gi}", open=True,
                               text=f"📁 {nome or SEM_PASTA_LABEL} ({len(arquivos)})",
                               values=("",))

            for fi, (rotulo, caminho) in enumerate(arquivos):
                self.arvore.insert(f"g{gi}", "end", iid=f"g{gi}f{fi}",
                                   text=rotulo, values=(caminho,))

        total = sum(len(a) for _, a in self.grupos)
        self.var_contagem.set(f"{total} arquivo(s) em {len(self.grupos)} grupo(s)")

        faixa = getattr(self, "faixa_tmdb", None)

        if faixa is not None:
            faixa.agendar()

    def _importar_pasta(self):
        def receber(grupos, nome, raiz):
            self.grupos, adic, ign = mesclar_grupos(self.grupos, grupos)
            self.grupos = self.grupos or [[None, []]]

            if not self.var_nome.get().strip() and nome:
                self.var_nome.set(nome)

            self._redesenhar_arquivos()

        JanelaImportarPasta(self, self.db, receber, grupos_atuais=self.grupos,
                            texto_botao="Adicionar ao cadastro")

    def _adicionar_arquivos(self):
        caminhos = filedialog.askopenfilenames(parent=self, title="Adicionar arquivos")

        if caminhos:
            novos = [[None, [(rotulo_sugerido(os.path.basename(c)), c)
                             for c in caminhos]]]
            self.grupos, _, _ = mesclar_grupos(self.grupos, novos)
            self._redesenhar_arquivos()

    def _novo_grupo(self):
        nome = limpar_rotulo_arquivo(
            pedir_texto(self, "Novo grupo", "Nome do grupo:") or "")

        if nome and all(normalizar_texto(n or "") != normalizar_texto(nome)
                        for n, _ in self.grupos):
            self.grupos.append([nome, []])
            self._redesenhar_arquivos()

    def _remover(self):
        arquivos = sorted((int(i[1:].split("f")[0]), int(i.split("f")[1]))
                          for i in self.arvore.selection() if "f" in i)

        for g, f in reversed(arquivos):
            del self.grupos[g][1][f]

        if arquivos:
            self.grupos = [g for g in self.grupos if g[1] or g[0] is not None] \
                or [[None, []]]
            self._redesenhar_arquivos()

    def _montar_passo4(self):
        quadro = ttk.Frame(self.area, style="Escuro.TFrame")
        self.texto_revisao = tk.Text(
            quadro, wrap="word", bg="#1c1c1c", fg="white", relief="flat",
            state="disabled", height=18)
        self.texto_revisao.pack(fill="both", expand=True)
        self.var_avisos = tk.StringVar()
        ttk.Label(quadro, textvariable=self.var_avisos, wraplength=px(720),
                  foreground="#ffb347", background=FUNDO_CARD).pack(
                      anchor="w", pady=6)
        return quadro

    def _montar_revisao(self):
        total = sum(len(a) for _, a in self.grupos)
        linhas = [
            ("Nome", self.var_nome.get()),
            ("O que é? (linha)", self.var_tipo.get()),
            ("Gêneros", self.var_generos.get()),
            ("Palavras-chave", self.var_palavras.get()),
            ("Participantes", self.var_participantes.get()),
            ("Diretor / autor", self.var_diretor.get()),
            ("Estúdio / editora", self.var_estudio.get()),
            ("Sinopse", self.texto_sinopse.get("1.0", tk.END).strip()[:300]),
            ("Capa", self.var_capa.get()),
            ("Arquivos", f"{total} em {len(self.grupos)} grupo(s)"),
        ]
        texto = "\n".join(f"{r}: {v or '—'}" for r, v in linhas)
        texto += "\n\nGrupos:\n" + "\n".join(
            f"  • {n or SEM_PASTA_LABEL}: {len(a)} arquivo(s)"
            for n, a in self.grupos)
        self.texto_revisao.configure(state="normal")
        self.texto_revisao.delete("1.0", tk.END)
        self.texto_revisao.insert("1.0", texto)
        self.texto_revisao.configure(state="disabled")
        avisos = []

        if not self.var_nome.get().strip():
            avisos.append("Falta o nome (passo 1).")

        if not total:
            avisos.append("Adicione ao menos um arquivo (passo 3).")

        if diagnosticar_capa(self.capa_selecionada) in ("ausente", "invalida"):
            avisos.append("A capa não é válida; escolha outra ou remova.")

        self.var_avisos.set("  ".join(avisos))

    # ----- navegação -----

    def _mostrar_passo(self, indice):
        for pagina in self.paginas:
            pagina.pack_forget()

        self._passo = indice
        self.paginas[indice].pack(fill="both", expand=True)
        self.var_titulo_passo.set(
            f"Passo {indice + 1} de {len(self.PASSOS)} — {self.PASSOS[indice]}")
        self.barra["value"] = indice + 1
        self.btn_voltar.configure(state="normal" if indice else "disabled")
        ultimo = indice == len(self.PASSOS) - 1
        self.btn_avancar.configure(
            text="💾 Salvar" if ultimo else "Avançar ▸",
            command=self._salvar if ultimo else self._avancar)

        if indice == 2:
            self._redesenhar_arquivos()
        elif indice == 3:
            self._montar_revisao()
        elif indice == 0:
            self.entry_nome.focus_set()

    def _validar_passo(self, indice):
        if indice == 0 and not self.var_nome.get().strip():
            messagebox.showwarning("Cadastro guiado",
                                   "Informe o nome do item.", parent=self)
            return False

        if indice == 2 and not any(a for _, a in self.grupos):
            return messagebox.askyesno(
                "Sem arquivos",
                "Nenhum arquivo foi adicionado. Avançar mesmo assim? "
                "(Só será possível salvar depois de adicionar.)", parent=self)

        return True

    def _avancar(self):
        if self._validar_passo(self._passo):
            self._mostrar_passo(min(self._passo + 1, len(self.PASSOS) - 1))

    def _voltar(self):
        self._mostrar_passo(max(self._passo - 1, 0))

    # ----- saída -----

    def _salvar(self):
        nome = self.var_nome.get().strip()

        if not nome:
            self._mostrar_passo(0)
            messagebox.showwarning("Cadastro guiado", "Informe o nome.", parent=self)
            return

        if not any(a for _, a in self.grupos):
            self._mostrar_passo(2)
            messagebox.showwarning("Cadastro guiado",
                                   "Adicione pelo menos um arquivo.", parent=self)
            return

        resultado = perguntar_titulo_repetido(
            self, self.db, nome, self.item, self.abrir_existente)

        if resultado != "salvar":
            return

        dados = (
            nome, codificar_grupos(self.grupos), self.capa_selecionada,
            self.var_palavras.get().strip(), self.var_generos.get().strip(),
            self.var_participantes.get().strip(),
            self.var_tipo.get().strip(),
            self.texto_sinopse.get("1.0", tk.END).strip(),
            self.var_tipo.get().strip(), self.var_diretor.get().strip(),
            self.var_estudio.get().strip(),
        )

        try:
            if self.item:
                self.db.atualizar(self.item[0], *dados)
            else:
                self.db.inserir(*dados)
        except sqlite3.Error as erro:
            messagebox.showerror("Erro ao salvar", str(erro), parent=self)
            return

        self._salvo = True
        antiga = self.item[3] if self.item else None

        if antiga and antiga != self.capa_selecionada:
            descartar_capa_orfa(self.db, antiga)

        self._capas_pendentes.discard(self.capa_selecionada)
        callback = self.on_salvar
        self.destroy()
        callback()

    def _tentar_fechar(self):
        if self.tem_alteracoes():
            resposta = messagebox.askyesnocancel(
                "Alterações não salvas",
                "Há alterações não salvas.\n\n"
                "Sim = Salvar · Não = Descartar · Cancelar = Continuar editando",
                parent=self)

            if resposta is None:
                return

            if resposta:
                self._salvar()
                return

        self._descartar_capas_pendentes()
        self.destroy()

    def _descartar_capas_pendentes(self):
        for caminho in list(self._capas_pendentes):
            try:
                os.remove(caminho)
            except OSError:
                pass

        self._capas_pendentes.clear()


# ---------- Carrossel ----------

class CarrosselLinha(tk.Frame):
    """
    Linha de capas.

    - Se todos os itens cabem na largura disponível, a linha fica ESTÁTICA:
      capas centralizadas em tamanho cheio, sem setas e sem autoplay.
    - Se não cabem, vira um carrossel circular (loop). Desenha-se uma capa
      além de cada borda visível, para a que entra deslizar de fora da
      tela em vez de surgir de repente.

    O modo é reavaliado a cada redesenho (por exemplo, ao redimensionar).
    """

    LARGURA_PADRAO_SLOTS = 7   # largura assumida antes do primeiro layout

    def __init__(
        self, master, itens, on_click, cache_imgs, viewport=None, acoes=None
    ):
        super().__init__(master, bg=FUNDO)

        self.itens = list(itens)
        self.on_click = on_click
        self.acoes = acoes            # favorito/coleções/menu (opcional)
        self.cache_imgs = cache_imgs
        self.viewport = viewport      # canvas de rolagem (p/ saber se está visível)
        self.centro_idx = 0
        self.animando = False
        self.pausado = False
        self.estatico = None          # definido em _desenhar

        self.job_autoplay = None
        self.job_animacao = None
        self.job_redesenho = None
        self._fila_movimento = 0       # no máx. 1 movimento esperando
        self._ultima_interacao = 0.0   # clique/tecla: segura o autoplay
        self._info_img = {}            # id do item -> (imagem_id, x, cy, escala)
        self._pendentes = {}           # imagem_id -> (capa, escala) ainda sem capa
        self.job_capas = None
        self._hover_id = None
        self._hover_img = None
        self._hover_t = 0.0
        self._anim_hover = Animador(self)

        self.largura_slot = TAM_CAPA[0] + px(20)
        self.altura_canvas = TAM_CAPA[1] + px(60)
        self._largura_desenhada = -1
        self._item_por_id = {}

        barra = tk.Frame(self, bg=FUNDO)
        barra.pack(fill="x")

        self.btn_esq = tk.Button(
            barra, text="◀", command=lambda: self.mover(-1),
            bg="#1a1a1a", fg="white", activebackground="#333",
            bd=0, font=("Segoe UI", 14, "bold"), width=2
        )
        self.btn_esq.pack(side="left", fill="y")

        self.btn_dir = tk.Button(
            barra, text="▶", command=lambda: self.mover(1),
            bg="#1a1a1a", fg="white", activebackground="#333",
            bd=0, font=("Segoe UI", 14, "bold"), width=2
        )
        self.btn_dir.pack(side="right", fill="y")

        # Foco visível (1 px, cor do fundo quando sem foco: sem salto de layout).
        self.canvas = tk.Canvas(
            barra, bg=FUNDO, highlightthickness=1,
            highlightbackground=FUNDO, highlightcolor="#555555",
            takefocus=True, height=self.altura_canvas
        )
        self.canvas.pack(side="left", fill="both", expand=True)
        self.canvas.image_refs = {}

        self.canvas.bind("<Configure>", self._ao_redimensionar)
        self.canvas.bind("<Motion>", self._ao_movimento)
        self.canvas.bind("<Leave>", lambda e: self._limpar_hover(True), add="+")
        self.canvas.bind("<Button-1>", self._ao_interagir, add="+")
        self.canvas.bind("<Left>", lambda e: self._tecla(-1))
        self.canvas.bind("<Right>", lambda e: self._tecla(1))

        # Uma única ligação por tag (antes eram 6 por item a cada redesenho).
        self.canvas.tag_bind("alvo", "<Button-1>", self._ao_clicar)
        self.canvas.tag_bind(
            "alvo", "<Enter>",
            lambda e: self.canvas.configure(cursor="hand2")
        )
        self.canvas.tag_bind(
            "alvo", "<Leave>",
            lambda e: self.canvas.configure(cursor="")
        )

        if acoes is not None:
            # Marcas de coração/pasta sobre a capa (fora da tag "alvo",
            # então o clique nelas não abre os detalhes).
            self.canvas.tag_bind("coracao", "<Button-1>", self._ao_clicar_coracao)
            self.canvas.tag_bind("pasta", "<Button-1>", self._ao_clicar_pasta)

            for marca in ("coracao", "pasta"):
                self.canvas.tag_bind(
                    marca, "<Enter>",
                    lambda e: self.canvas.configure(cursor="hand2")
                )
                self.canvas.tag_bind(
                    marca, "<Leave>",
                    lambda e: self.canvas.configure(cursor="")
                )

            for marca in ("alvo", "coracao", "pasta"):
                self.canvas.tag_bind(
                    marca, BOTAO_MENU_CONTEXTO, self._ao_menu_contexto
                )

        self.bind("<Enter>", self._pausar_autoplay)
        self.bind("<Leave>", self._retomar_autoplay)
        self.canvas.bind("<Enter>", self._pausar_autoplay, add="+")
        self.canvas.bind("<Leave>", self._retomar_autoplay, add="+")
        self.bind("<Destroy>", self._ao_destruir, add="+")

        self._desenhar()
        self._agendar_autoplay()

    # ----- layout -----

    def _ao_redimensionar(self, event=None):
        # Ignora Configure que não mudou a largura e agrupa os demais num
        # único redesenho (antes: um redesenho completo por evento).
        if event is not None and event.width == self._largura_desenhada:
            return

        if self.job_redesenho is None and widget_existe(self):
            self.job_redesenho = self.after_idle(self._redesenhar)

    def _redesenhar(self):
        self.job_redesenho = None

        # Ao fim da animação o _desenhar já é chamado com a largura atual.
        if not self.animando and widget_existe(self.canvas):
            self._desenhar()
            self._revalidar_hover()

    def _escala_para_distancia(self, distancia):
        distancia = abs(distancia)

        if distancia <= 2:
            return 1.0
        if distancia == 3:
            return 0.9
        if distancia == 4:
            return 0.8
        return 0.7

    def _definir_modo(self, estatico):
        if estatico == self.estatico:
            return

        self.estatico = estatico

        if estatico:
            # Mantém o espaço (width=2) para não mexer no layout.
            for botao in (self.btn_esq, self.btn_dir):
                botao.configure(text="", state="disabled", bg=FUNDO)
        else:
            self.btn_esq.configure(text="◀", state="normal", bg="#1a1a1a")
            self.btn_dir.configure(text="▶", state="normal", bg="#1a1a1a")

    def _posicoes(self, largura):
        """Lista de (deslocamento_em_slots, índice_do_item, escala)."""
        n = len(self.itens)

        if self.estatico:
            meio = (n - 1) / 2
            return [(i - meio, i, 1.0) for i in range(n)]

        # Slot visível se |offset| < largura/(2*slot) + 0.5; o teto desse
        # valor já inclui uma capa fora da borda para a animação.
        alcance = math.ceil(largura / self.largura_slot / 2 + 0.5)

        return [
            (
                offset,
                (self.centro_idx + offset) % n,
                self._escala_para_distancia(offset)
            )
            for offset in range(-alcance, alcance + 1)
        ]

    def _obter_imagem(self, capa, escala):
        return obter_foto(
            capa,
            max(1, int(TAM_CAPA[0] * escala)),
            max(1, int(TAM_CAPA[1] * escala)),
            self.cache_imgs
        )

    INTERVALO_CAPAS_MS = 30

    def _imagem_ou_placeholder(self, capa, escala):
        """
        Capa pronta, ou o quadro cinza enquanto ela é lida em segundo plano
        (devolve também se ficou pendente). Ler e redimensionar as capas aqui
        travava a rolagem a cada linha nova que aparecia.
        """
        largura, altura = CacheFotos.tamanho_em(escala)
        foto = self.cache_imgs.foto_pronta(capa, largura, altura)

        if foto is None:
            return self.cache_imgs.placeholder(largura, altura), True

        return foto, False

    def _agendar_capas(self):
        if (
            self._pendentes and self.job_capas is None
            and widget_existe(self)
        ):
            self.job_capas = self.after(
                self.INTERVALO_CAPAS_MS, self._completar_capas)

    def _completar_capas(self):
        """Troca os quadros cinza pelas capas que já foram lidas."""
        self.job_capas = None

        if not widget_existe(self.canvas):
            return

        inicio = time.perf_counter()

        for imagem_id, (capa, escala) in list(self._pendentes.items()):
            if imagem_id == self._hover_img:
                continue      # o hover já desenha essa capa

            largura, altura = CacheFotos.tamanho_em(escala)

            if not self.cache_imgs.base_pronta(capa):
                continue

            foto = self.cache_imgs.foto(capa, largura, altura)
            del self._pendentes[imagem_id]

            if self.canvas.type(imagem_id):
                self.canvas.itemconfigure(imagem_id, image=foto)
                self.canvas.image_refs[imagem_id] = foto

            if time.perf_counter() - inicio > 0.008:
                break

        self._agendar_capas()

    def _desenhar(self):
        if not widget_existe(self.canvas):
            return

        canvas = self.canvas
        canvas.delete("all")
        canvas.image_refs = {}
        self._pendentes = {}
        self._item_por_id = {}
        self._info_img = {}
        self._anim_hover.cancelar()
        self._hover_id = self._hover_img = None
        self._hover_t = 0.0

        largura_real = canvas.winfo_width()
        self._largura_desenhada = largura_real

        largura = (
            largura_real if largura_real > 1
            else self.largura_slot * self.LARGURA_PADRAO_SLOTS
        )

        # Estático quando todos os itens cabem inteiros na largura.
        capacidade = max(1, int(largura // self.largura_slot))
        self._definir_modo(len(self.itens) <= capacidade)

        if not self.itens:
            return

        centro_x = largura / 2
        centro_y = TAM_CAPA[1] / 2 + 10

        for offset, idx, escala in self._posicoes(largura):
            x = centro_x + offset * self.largura_slot
            item = self.itens[idx]
            foto, pendente = self._imagem_ou_placeholder(item[3], escala)

            imagem_id = canvas.create_image(
                x, centro_y, image=foto, tags=("mov", "alvo")
            )
            canvas.image_refs[imagem_id] = foto

            if pendente:
                self._pendentes[imagem_id] = (item[3], escala)
            self._info_img[item[0]] = (imagem_id, x, centro_y, escala)

            texto_id = canvas.create_text(
                x,
                centro_y + TAM_CAPA[1] * escala / 2 + 16,
                text=item[1],
                fill="white",
                font=("Segoe UI", max(7, int(9 * escala)), "bold"),
                width=int(TAM_CAPA[0] * escala),
                justify="center",
                tags=("mov", "alvo")
            )

            self._item_por_id[imagem_id] = item
            self._item_por_id[texto_id] = item

            if self.acoes is not None:
                self._desenhar_marcas(item, x, centro_y, escala)

        self._agendar_capas()

    def _desenhar_marcas(self, item, x, centro_y, escala):
        """Coração (canto direito) e pasta (canto esquerdo) sobre a capa."""
        meia_largura = TAM_CAPA[0] * escala / 2
        topo = centro_y - TAM_CAPA[1] * escala / 2 + 15
        raio = 11
        favorito = self.acoes.eh_favorito(item[0])

        for marca, cx, glifo, cor in (
            (
                "coracao", x + meia_largura - 15,
                "♥" if favorito else "♡",
                COR_FAVORITO if favorito else "white"
            ),
            ("pasta", x - meia_largura + 15, "📁", "white"),
        ):
            fundo = self.canvas.create_oval(
                cx - raio, topo - raio, cx + raio, topo + raio,
                fill="#141414", outline="#555555",
                tags=("mov", marca)
            )
            texto = self.canvas.create_text(
                cx, topo, text=glifo, fill=cor,
                font=("Segoe UI", 10 if marca == "coracao" else 9),
                tags=("mov", marca)
            )
            self._item_por_id[fundo] = item
            self._item_por_id[texto] = item

        if self.acoes.modo_selecao():
            marcado = self.acoes.esta_selecionado(item[0])
            cx, cy = x, topo + TAM_CAPA[1] * escala - 38
            fundo = self.canvas.create_oval(
                cx - 14, cy - 14, cx + 14, cy + 14,
                fill=COR_DESTAQUE if marcado else "#141414",
                outline="white", width=2, tags=("mov", "selecao")
            )
            texto = self.canvas.create_text(
                cx, cy, text="✔" if marcado else "", fill="white",
                font=("Segoe UI", 12, "bold"), tags=("mov", "selecao")
            )
            self._item_por_id[fundo] = item
            self._item_por_id[texto] = item

    def atualizar_favoritos(self, favoritos=None):
        """Redesenha as marcas (usa acoes.eh_favorito, já atualizado)."""
        if not self.animando and widget_existe(self.canvas):
            self._desenhar()

    atualizar_selecao = atualizar_favoritos

    def _item_sob_cursor(self):
        atual = self.canvas.find_withtag("current")
        return self._item_por_id.get(atual[0]) if atual else None

    def _ao_clicar_coracao(self, event):
        item = self._item_sob_cursor()

        if item is not None:
            self.acoes.alternar_favorito(item)

    def _ao_clicar_pasta(self, event):
        item = self._item_sob_cursor()

        if item is not None:
            self.acoes.abrir_colecoes(item)

    def _ao_menu_contexto(self, event):
        item = self._item_sob_cursor()

        if item is not None:
            self.acoes.menu_contexto(event, item)

    def _ao_clicar(self, event):
        atual = self.canvas.find_withtag("current")

        if atual:
            item = self._item_por_id.get(atual[0])

            if item is not None:
                self.on_click(item)

    # ----- hover (sobreposição escura sobre a capa sob o cursor) -----

    DURACAO_HOVER_MS = 180

    def _ao_movimento(self, event):
        if self.animando or not CONFIG_ANIM.ativo("anim_zoom"):
            return

        atual = self.canvas.find_withtag("current")
        self._atualizar_hover(
            self._item_por_id.get(atual[0]) if atual else None)

    def _revalidar_hover(self):
        """
        Reavalia o item sob o cursor sem esperar um novo <Motion>: o
        redesenho ao fim de uma animação ou do redimensionamento não gera
        evento de mouse, e a capa que parou sob o cursor ficava sem hover.
        """
        if not widget_existe(self.canvas) or self.animando:
            return

        try:
            x = self.canvas.winfo_pointerx() - self.canvas.winfo_rootx()
            y = self.canvas.winfo_pointery() - self.canvas.winfo_rooty()
        except tk.TclError:
            return

        item = None

        if 0 <= x < self.canvas.winfo_width() and 0 <= y < self.canvas.winfo_height():
            achados = self.canvas.find_overlapping(x, y, x, y)
            item = next(
                (self._item_por_id[i] for i in reversed(achados)
                 if i in self._item_por_id), None)

        self._atualizar_hover(item)

    def _atualizar_hover(self, item):
        if not CONFIG_ANIM.ativo("anim_zoom"):
            return

        item_id = item[0] if item else None

        if item_id == self._hover_id:
            return

        self._limpar_hover(False)

        if item is None or (self.acoes and self.acoes.modo_selecao()):
            return

        info = self._info_img.get(item_id)

        if info is None:
            return

        self._hover_id = item_id
        self._hover_img = info[0]
        self._criar_sobreposicao(item, info)
        origem = self._hover_t

        self._anim_hover.rodar(
            self.DURACAO_HOVER_MS,
            lambda t: self._quadro_hover(item, t, info[3]),
            chave="anim_zoom")

    @staticmethod
    def _tam_capa(escala):
        """Tamanho exato usado ao desenhar a capa nessa escala."""
        return (
            max(1, int(TAM_CAPA[0] * escala)),
            max(1, int(TAM_CAPA[1] * escala)))

    def _foto_hover(self, item, passo, escala):
        largura, altura = self._tam_capa(escala)
        return self.cache_imgs.foto_hover(
            item[3], largura, altura, passo,
            zoom=self.winfo_toplevel().winfo_width() >= CardWidget.LARGURA_MIN_ZOOM
        )

    def _quadro_hover(self, item, t, escala):
        if (
            self._hover_img is None or not widget_existe(self.canvas)
            or self._hover_id != item[0]
        ):
            return

        self._hover_t = t
        foto = self._foto_hover(
            item, round(t * CacheFotos.PASSOS_HOVER), escala)
        self.canvas.itemconfigure(self._hover_img, image=foto)
        self.canvas.image_refs[self._hover_img] = foto
        mistura = max(0.0, min(1.0, (t - 0.15) / 0.85))
        self.canvas.itemconfigure(
            "ov_titulo", fill=misturar_cor("#1c1c1c", "#ffffff", mistura))
        self.canvas.itemconfigure(
            "ov_generos", fill=misturar_cor("#1c1c1c", "#d0d0d0", mistura))
        self.canvas.itemconfigure(
            "ov_btn", fill=misturar_cor("#1c1c1c", COR_DESTAQUE, mistura))
        self.canvas.itemconfigure(
            "ov_btn_txt", fill=misturar_cor("#1c1c1c", "#ffffff", mistura))

    def _criar_sobreposicao(self, item, info):
        _, x, cy, escala = info
        c = self.canvas
        w, h = self._tam_capa(escala)
        corpo = max(7, int(10 * escala))
        base = ("mov", "alvo", "ov")
        ids = [
            c.create_text(
                x, cy - h * 0.16, text=item[1], width=w - 20,
                justify="center", font=("Segoe UI", corpo, "bold"),
                fill="#1c1c1c", tags=base + ("ov_titulo",))
        ]
        generos = ", ".join(partes_tags(item[5] or "")[:3])

        if generos:
            ids.append(c.create_text(
                x, cy + h * 0.08, text=generos, width=w - 20,
                justify="center", font=("Segoe UI", max(6, corpo - 2)),
                fill="#1c1c1c", tags=base + ("ov_generos",)))

        ids.append(c.create_rectangle(
            x - w / 2 + 44 * escala, cy + h / 2 - 46 * escala,
            x + w / 2 - 12 * escala, cy + h / 2 - 14 * escala,
            fill="#1c1c1c", outline="", tags=base + ("ov_btn",)))
        ids.append(c.create_text(
            x + 16 * escala, cy + h / 2 - 30 * escala, text="Detalhes",
            font=("Segoe UI", max(6, int(9 * escala)), "bold"),
            fill="#1c1c1c", tags=base + ("ov_btn_txt",)))

        for i in ids:
            self._item_por_id[i] = item

        for marca in ("coracao", "pasta", "selecao"):
            c.tag_raise(marca)

    def _limpar_hover(self, animar=False):
        """Remove a sobreposição (na hora; o fade de saída é curto demais
        para valer o custo de mais um quadro de animação)."""
        self._anim_hover.cancelar()

        if self._hover_img is not None and widget_existe(self.canvas):
            item = self._item_por_id.get(self._hover_img)
            self.canvas.delete("ov")

            if self._hover_id is not None:
                info = self._info_img.get(self._hover_id)
                dados = next(
                    (i for i in self.itens if i[0] == self._hover_id), None)

                if info and dados and self.canvas.type(info[0]):
                    foto, pendente = self._imagem_ou_placeholder(
                        dados[3], info[3])
                    self.canvas.itemconfigure(info[0], image=foto)
                    self.canvas.image_refs[info[0]] = foto

                    if pendente:
                        self._pendentes[info[0]] = (dados[3], info[3])
                        self._agendar_capas()
                    else:
                        self._pendentes.pop(info[0], None)

        self._hover_id = self._hover_img = None
        self._hover_t = 0.0

    # ----- teclado / interação -----

    def _ao_interagir(self, event=None):
        self._ultima_interacao = time.monotonic()
        self.canvas.focus_set()

    def _tecla(self, delta):
        self._ultima_interacao = time.monotonic()
        self.mover(delta)
        return "break"

    # ----- movimento -----

    def mover(self, delta):
        # Linha estática (tudo cabe) ou com 1 item: nada para rolar.
        if self.estatico or len(self.itens) <= 1:
            return

        if self.animando:
            # Nunca dois movimentos ao mesmo tempo: guarda só o último.
            self._fila_movimento = delta
            return

        self._limpar_hover(False)
        self.animando = True

        if not CONFIG_ANIM.ativo():
            self.centro_idx = (self.centro_idx + delta) % len(self.itens)
            self._terminar_movimento()
            return

        self._animar_transicao(delta)

    def _terminar_movimento(self):
        self.animando = False
        self._desenhar()
        pendente, self._fila_movimento = self._fila_movimento, 0

        if pendente:
            self.mover(pendente)
        else:
            self._revalidar_hover()

    def _animar_transicao(self, delta, passos=10):
        deslocamento = -delta * self.largura_slot
        anterior = 0.0

        def passo(i=1):
            nonlocal anterior
            self.job_animacao = None

            if not widget_existe(self.canvas):
                return

            t = i / passos
            ease = 0.5 - 0.5 * math.cos(math.pi * t)
            atual = ease * deslocamento

            # Uma chamada move todas as capas e legendas (tag "mov").
            self.canvas.move("mov", atual - anterior, 0)
            anterior = atual

            if i < passos:
                self.job_animacao = self.after(16, lambda: passo(i + 1))
            else:
                self.centro_idx = (self.centro_idx + delta) % len(self.itens)
                self._terminar_movimento()

        passo()

    # ----- autoplay -----

    def _pausar_autoplay(self, event=None):
        self.pausado = True

    def _retomar_autoplay(self, event=None):
        self.pausado = False

    def _visivel(self):
        """True se a linha está na área visível da tela (e a janela aberta)."""
        referencia = self.viewport or self.winfo_toplevel()

        try:
            if not self.winfo_viewable():
                return False

            topo = self.winfo_rooty()
            base = topo + self.winfo_height()
            ref_topo = referencia.winfo_rooty()
            ref_base = ref_topo + referencia.winfo_height()

            return base > ref_topo and topo < ref_base
        except tk.TclError:
            return False

    def _agendar_autoplay(self):
        if widget_existe(self):
            self.job_autoplay = self.after(
                random.randint(3000, 7000), self._autoplay_tick
            )

    def _autoplay_tick(self):
        self.job_autoplay = None

        if not widget_existe(self):
            return

        # Só avança se for carrossel de verdade e estiver visível: antes,
        # todas as linhas (inclusive fora da tela) animavam e redesenhavam.
        if (
            CONFIG_ANIM.ativo("anim_autoplay")
            and not self.pausado
            and time.monotonic() - self._ultima_interacao > 8
            and self.canvas.focus_get() is not self.canvas
            and not self.animando
            and not self.estatico
            and len(self.itens) > 1
            and time.monotonic()
            - getattr(self.viewport, "_ultima_rolagem", 0.0) > 1.5
            and self._visivel()
        ):
            self.mover(1)

        self._agendar_autoplay()

    def _ao_destruir(self, event):
        if event.widget is self:
            self._anim_hover.cancelar()

            for atributo in (
                "job_autoplay", "job_animacao", "job_redesenho", "job_capas"
            ):
                cancelar_job(self, getattr(self, atributo))
                setattr(self, atributo, None)


# ---------- Grade (modo biblioteca) ----------

class GradeBiblioteca(tk.Frame):
    """
    Grade responsiva e VIRTUALIZADA de capas (CardWidget).

    - A altura total da grade é reservada desde o início (no scrollregion
      do canvas, `_fim_virtual`): a posição de rolagem é correta mesmo
      com milhares de itens e rolar rápido nunca "bate" no fim de um
      conteúdo ainda não criado. Nenhum frame gigante é criado (janelas
      muito altas são lentas e quebram a pintura em grandes catálogos).
    - Cada card é uma janela do próprio canvas de rolagem, posicionada em
      coordenadas absolutas. Só existem cards para as linhas visíveis mais
      uma folga acima e abaixo; ao rolar, os que saem da área são
      reaproveitados (definir_item) para os que entram: o número de
      widgets é constante, então rolar custa o mesmo com 50 ou 5 000
      itens.
    - As capas são lidas em segundo plano; enquanto não chegam, o card
      mostra um quadro cinza (nada trava e nada fica em branco).
    - O número de colunas acompanha a largura (a capa nunca encolhe).
    """

    MARGEM_X = px(8)
    MARGEM_Y = px(8)
    LARGURA_CELULA = TAM_CAPA[0] + px(16) + 2 * MARGEM_X
    ALTURA_CELULA = TAM_CAPA[1] + px(80) + 2 * MARGEM_Y
    LINHAS_FOLGA = 2          # linhas extras acima/abaixo da área visível
    LINHAS_PRE_CARGA = 3      # linhas além da folga cujas capas são pré-lidas
    MAX_LIVRES = 90           # cards reserva mantidos (o resto é destruído)
    INTERVALO_IMAGENS_MS = 24
    ORCAMENTO_IMAGENS_S = 0.008

    def __init__(
        self, master, itens, on_click, on_edit, on_delete, cache_imgs,
        viewport, acoes=None, favoritos=frozenset(), fracao_inicial=0.0
    ):
        # Este frame é só a "reserva de lugar" no fluxo da página (1 px de
        # altura); os cards ficam no canvas de rolagem.
        super().__init__(master, bg=FUNDO, height=1)

        self.itens = list(itens)
        self.on_click = on_click
        self.on_edit = on_edit
        self.on_delete = on_delete
        self.cache_imgs = cache_imgs
        self.viewport = viewport
        self.acoes = acoes
        self.favoritos = set(favoritos)
        self.cards = []              # cards ativos, por ordem de índice
        self._ativos = {}            # índice do item -> card
        self._id_janela = {}         # card -> id do item-janela no canvas
        self._topo = 0               # y/x da reserva nas coords do canvas
        self._esquerda = 0
        self._largura_viewport = 0
        self._livres = []            # cards reserva (já criados)
        self._pendentes = set()      # cards esperando a capa ser lida
        self.colunas = 0
        self._largura_celula = self.LARGURA_CELULA
        self._janela = None
        self._job_imagens = None
        self._job_reflow = None
        self._job_ajuste = None

        self.bind("<Configure>", self._ao_redimensionar, add="+")
        self.bind("<Destroy>", self._ao_destruir, add="+")
        self._ouvinte = self._atualizar_janela
        observar_rolagem(self.viewport, self._ouvinte)

        self._reflow(forcar=True)
        # Depois do primeiro layout a posição real da grade é conhecida.
        self._job_ajuste = self.after_idle(self._ajustar_apos_layout)

    # ----- geometria -----

    def _largura_disponivel(self):
        # Vem do canvas (não do frame desta grade): quando a grade está
        # fora da tela o Tk não redimensiona a janela embutida, e a largura
        # do frame ficaria desatualizada após redimensionar a janela.
        try:
            largura = self.viewport.winfo_width() - 2 * self._esquerda
        except tk.TclError:
            largura = 0

        if largura <= 1:
            largura = self.winfo_width()

        return largura if largura > 1 else self.LARGURA_CELULA * COLUNAS_GRID

    def _calcular_colunas(self):
        return max(1, int(self._largura_disponivel() // self.LARGURA_CELULA))

    def _total_linhas(self):
        if not self.itens or not self.colunas:
            return 0

        return math.ceil(len(self.itens) / self.colunas)

    def _posicao_no_canvas(self):
        """
        (x, y) da reserva de lugar nas coordenadas do canvas. Soma os
        deslocamentos dentro do frame embutido (ele fica em 0,0), sem
        depender da posição na tela, que só é atualizada no próximo
        redesenho do canvas (e ficaria atrasada logo após rolar).
        """
        return posicao_no_canvas(self, self.viewport)

    def _topo_no_canvas(self):
        return self._posicao_no_canvas()[1]

    def _faixa_de_linhas(self):
        """(primeira, última) linha a materializar, com a folga."""
        total = self._total_linhas()

        if not total:
            return 0, -1

        try:
            altura_vp = max(self.viewport.winfo_height(), 1)

            # (a reserva de lugar pode estar fora da tela e o Tk a desmapeia;
            # só o tamanho do viewport diz se o layout já aconteceu)
            if altura_vp > 1 and self.winfo_width() > 1:
                y0 = self.viewport.canvasy(0) - self._topo_no_canvas()
            else:
                y0 = 0
                altura_vp = max(altura_vp, 600)
        except tk.TclError:
            y0, altura_vp = 0, 600

        y1 = y0 + altura_vp
        primeira = int(y0 // self.ALTURA_CELULA) - self.LINHAS_FOLGA
        ultima = int(y1 // self.ALTURA_CELULA) + self.LINHAS_FOLGA
        primeira = max(0, min(primeira, total - 1))
        ultima = max(primeira, min(ultima, total - 1))
        return primeira, ultima

    # ----- layout -----

    def _ao_redimensionar(self, event=None):
        if self._job_reflow is None and widget_existe(self):
            self._job_reflow = self.after_idle(self._reflow_agendado)

    def _reflow_agendado(self):
        self._job_reflow = None
        self._reflow()

    def _ajustar_apos_layout(self):
        self._job_ajuste = None

        if widget_existe(self):
            self._reflow()
            self._atualizar_janela(forcar=True)

    def _reflow(self, forcar=False):
        # A margem esquerda atual entra no cálculo das colunas.
        esquerda, topo = self._posicao_no_canvas()
        mudou_lugar = (esquerda, topo) != (self._esquerda, self._topo)
        self._esquerda = esquerda
        colunas = self._calcular_colunas()
        largura = self._largura_disponivel()
        celula = max(self.LARGURA_CELULA, largura / colunas)

        if (
            colunas == self.colunas
            and abs(celula - self._largura_celula) < 1
            and not mudou_lugar
            and not forcar
        ):
            return

        mudou_colunas = colunas != self.colunas
        self.colunas = colunas
        self._largura_celula = celula
        self._topo = topo
        self._atualizar_fim_virtual()

        if mudou_colunas:
            # O índice → (linha, coluna) mudou: devolve tudo ao reserva e
            # remonta a área visível.
            self._liberar(list(self._ativos))
            self._janela = None
            self._atualizar_janela(forcar=True)
        else:
            for indice, card in self._ativos.items():
                self._posicionar(card, indice)

    def _atualizar_fim_virtual(self):
        """Informa ao canvas onde a grade termina (altura total virtual)."""
        if not widget_existe(self.viewport):
            return

        self.viewport._fim_virtual = (
            self._topo + self._total_linhas() * self.ALTURA_CELULA + 12)
        atualizar_scrollregion(self.viewport)

    def _posicionar(self, card, indice):
        linha, coluna = divmod(indice, self.colunas)
        x = self._esquerda + coluna * self._largura_celula + (
            self._largura_celula - (TAM_CAPA[0] + px(16))) / 2
        y = self._topo + linha * self.ALTURA_CELULA + self.MARGEM_Y
        id_janela = self._id_janela[card]
        self.viewport.coords(id_janela, int(x), int(y))
        self.viewport.itemconfigure(id_janela, state="normal")

    # ----- virtualização -----

    def _liberar(self, indices):
        for indice in indices:
            card = self._ativos.pop(indice, None)

            if card is None:
                continue

            self.viewport.itemconfigure(self._id_janela[card], state="hidden")
            self._pendentes.discard(card)
            self._livres.append(card)

        while len(self._livres) > self.MAX_LIVRES:
            self._destruir_card(self._livres.pop())

    def _destruir_card(self, card):
        id_janela = self._id_janela.pop(card, None)

        try:
            if id_janela is not None:
                self.viewport.delete(id_janela)

            card.destroy()
        except tk.TclError:
            pass

    def _obter_card(self, indice):
        item = self.itens[indice]
        favorito = item[0] in self.favoritos

        if self._livres:
            card = self._livres.pop()
            pendente = card.definir_item(item, favorito)
        else:
            card = CardWidget(
                self.viewport, item, self.on_click, self.on_edit,
                self.on_delete, self.cache_imgs, acoes=self.acoes,
                favorito=favorito, assincrono=True
            )
            self._id_janela[card] = self.viewport.create_window(
                0, 0, window=card, anchor="nw", state="hidden")
            pendente = card.imagem_pendente

        if pendente:
            self._pendentes.add(card)

        return card

    def _atualizar_janela(self, forcar=False):
        if not widget_existe(self) or not self.colunas:
            return

        # A janela pode ter sido redimensionada com a grade fora da tela.
        if self.viewport.winfo_width() != self._largura_viewport:
            self._largura_viewport = self.viewport.winfo_width()
            self._reflow()

        primeira, ultima = self._faixa_de_linhas()
        chave = (primeira, ultima, self.colunas)

        if chave == self._janela and not forcar:
            return

        self._janela = chave

        if ultima < primeira:
            return

        desejados = range(
            primeira * self.colunas,
            min(len(self.itens), (ultima + 1) * self.colunas))
        conjunto = set(desejados)
        self._liberar([i for i in self._ativos if i not in conjunto])

        for indice in desejados:
            if indice not in self._ativos:
                card = self._obter_card(indice)
                self._ativos[indice] = card
                self._posicionar(card, indice)

        self.cards = [self._ativos[i] for i in sorted(self._ativos)]
        self._pre_carregar(ultima)
        self._agendar_imagens()

    def _pre_carregar(self, ultima_linha):
        """Pede (em 2º plano) as capas das linhas logo além da folga."""
        total = self._total_linhas()
        inicio = (ultima_linha + 1) * self.colunas
        fim = min(len(self.itens),
                  (min(total, ultima_linha + 1 + self.LINHAS_PRE_CARGA))
                  * self.colunas)
        self.cache_imgs.pre_carregar(
            [self.itens[i][3] for i in range(inicio, fim)])

    # ----- capas pendentes -----

    def _agendar_imagens(self):
        if self._pendentes and self._job_imagens is None and widget_existe(self):
            self._job_imagens = self.after(
                self.INTERVALO_IMAGENS_MS, self._passo_imagens)

    def _passo_imagens(self):
        self._job_imagens = None

        if not widget_existe(self):
            return

        inicio = time.perf_counter()

        for card in list(self._pendentes):
            if card.completar_imagem():
                self._pendentes.discard(card)

            if time.perf_counter() - inicio > self.ORCAMENTO_IMAGENS_S:
                break

        self._agendar_imagens()

    def _completa(self):
        """Compatibilidade: a grade virtual sempre 'tem' todos os itens."""
        return True

    # ----- favoritos / seleção -----

    def atualizar_favoritos(self, favoritos):
        self.favoritos = set(favoritos)

        for card in self.cards:
            if widget_existe(card):
                card.definir_favorito(card.item[0] in self.favoritos)

    def atualizar_selecao(self, *_):
        for card in self.cards:
            if widget_existe(card) and self.acoes is not None:
                card.definir_selecionado(
                    self.acoes.esta_selecionado(card.item[0]))

    def _ao_destruir(self, event):
        if event.widget is self:
            deixar_de_observar_rolagem(self.viewport, self._ouvinte)

            for job in (self._job_imagens, self._job_reflow, self._job_ajuste):
                cancelar_job(self, job)

            self._job_imagens = self._job_reflow = self._job_ajuste = None

            # Os cards moram no canvas (não neste frame): remove-os aqui.
            for card in list(self._id_janela):
                self._destruir_card(card)

            self._ativos.clear()
            self._livres.clear()
            self._pendentes.clear()
            self.cards = []

            if widget_existe(self.viewport):
                self.viewport._fim_virtual = None


# ---------- Carrosséis virtualizados (muitos gêneros) ----------

class LinhasVirtuais(tk.Frame):
    """
    Pilha de linhas de carrossel (título + CarrosselLinha) para catálogos
    com MUITOS gêneros. Em vez de um frame com dezenas de milhares de
    pixels de altura (lento de mover e acima do limite de 32 767 px do
    sistema de janelas), cada linha é uma janela do canvas de rolagem e só
    existem as linhas visíveis mais uma de folga.

    `criar_linha(canvas, titulo, itens)` devolve (bloco, carrossel); o
    bloco é um widget com a altura de uma linha (igual para todas).
    """

    FOLGA = 1

    def __init__(self, master, viewport, secoes, criar_linha):
        super().__init__(master, bg=FUNDO, height=1)
        self.viewport = viewport
        self.secoes = list(secoes)
        self.criar_linha = criar_linha
        self.altura_linha = 0
        self.favoritos = None
        self._ativas = {}              # índice -> (bloco, carrossel, id)
        self._topo = 0
        self._largura = 0
        self._janela = None
        self._job_ajuste = None
        self._medindo = False
        self.bind("<Configure>", self._ao_configurar, add="+")
        self.bind("<Destroy>", self._ao_destruir, add="+")
        self._ouvinte = self._atualizar_janela
        observar_rolagem(self.viewport, self._ouvinte)
        self._job_ajuste = self.after_idle(self._ajustar_apos_layout)
        self._atualizar_janela(forcar=True)

    # ----- geometria -----

    def _medir_altura(self):
        """Altura de uma linha, medida na primeira que for criada."""
        if self.altura_linha:
            return

        # update_idletasks() abaixo pode executar tarefas ociosas desta
        # mesma linha: `_medindo` impede a reentrada.
        self._medindo = True

        try:
            titulo, itens = self.secoes[0]
            bloco, carrossel = self.criar_linha(self.viewport, titulo, itens)
            bloco.update_idletasks()
            self.altura_linha = max(1, bloco.winfo_reqheight())
            id_janela = self.viewport.create_window(
                0, 0, window=bloco, anchor="nw", state="hidden")
            self._ativas[0] = (bloco, carrossel, id_janela)
        finally:
            self._medindo = False

    def _faixa(self):
        total = len(self.secoes)
        altura_vp = max(self.viewport.winfo_height(), 1)

        if altura_vp > 1 and self.winfo_width() > 1:
            y0 = self.viewport.canvasy(0) - self._topo
        else:
            y0, altura_vp = 0, max(altura_vp, 600)

        primeira = max(0, min(int(y0 // self.altura_linha) - self.FOLGA,
                              total - 1))
        ultima = max(primeira, min(
            int((y0 + altura_vp) // self.altura_linha) + self.FOLGA,
            total - 1))
        return primeira, ultima

    def _ao_configurar(self, event=None):
        if self._job_ajuste is None and widget_existe(self):
            self._job_ajuste = self.after_idle(self._ajustar_apos_layout)

    def _ajustar_apos_layout(self):
        self._job_ajuste = None

        if not widget_existe(self) or self._medindo:
            return

        _, topo = posicao_no_canvas(self, self.viewport)
        largura = max(self.viewport.winfo_width(), 1)

        if topo != self._topo or largura != self._largura:
            self._topo, self._largura = topo, largura
            self._janela = None

            for indice, (_, _, id_janela) in self._ativas.items():
                self._colocar(indice, id_janela)

            self._atualizar_fim_virtual()

        self._atualizar_janela(forcar=True)

    def _atualizar_fim_virtual(self):
        if not widget_existe(self.viewport) or not self.altura_linha:
            return

        self.viewport._fim_virtual = (
            self._topo + len(self.secoes) * self.altura_linha + 12)
        atualizar_scrollregion(self.viewport)

    def _colocar(self, indice, id_janela):
        self.viewport.coords(
            id_janela, 0, self._topo + indice * self.altura_linha)
        self.viewport.itemconfigure(
            id_janela, width=self._largura, height=self.altura_linha,
            state="normal")

    # ----- virtualização -----

    def _atualizar_janela(self, forcar=False):
        if not widget_existe(self) or not self.secoes or self._medindo:
            return

        self._medir_altura()

        # Janela redimensionada com as linhas fora da tela: o Tk não avisa.
        if self._largura and self.viewport.winfo_width() != self._largura:
            self._ajustar_apos_layout()
            return

        if not self._largura:
            self._topo = posicao_no_canvas(self, self.viewport)[1]
            self._largura = max(self.viewport.winfo_width(), 1)

        esperado = self._topo + len(self.secoes) * self.altura_linha + 12

        if getattr(self.viewport, "_fim_virtual", None) != esperado:
            self._atualizar_fim_virtual()

        primeira, ultima = self._faixa()

        if (primeira, ultima) == self._janela and not forcar:
            return

        self._janela = (primeira, ultima)

        # Histerese de uma linha: não destrói/recria na borda da rolagem.
        for indice in [
            i for i in self._ativas
            if i < primeira - 1 or i > ultima + 1
        ]:
            bloco, _, id_janela = self._ativas.pop(indice)

            try:
                self.viewport.delete(id_janela)
                bloco.destroy()
            except tk.TclError:
                pass

        for indice in range(primeira, ultima + 1):
            if indice not in self._ativas:
                titulo, itens = self.secoes[indice]
                bloco, carrossel = self.criar_linha(
                    self.viewport, titulo, itens)
                id_janela = self.viewport.create_window(
                    0, 0, window=bloco, anchor="nw", state="hidden")
                self._ativas[indice] = (bloco, carrossel, id_janela)

            self._colocar(indice, self._ativas[indice][2])

        self._pre_carregar(ultima)

    LINHAS_PRE_CARGA = 2
    CAPAS_POR_LINHA = 8       # as que aparecem primeiro (início e fim da fila)

    def _pre_carregar(self, ultima):
        """
        Pede em segundo plano as capas das próximas linhas: quando elas
        entram na tela as capas já estão prontas (sem quadro cinza).
        """
        cache = None

        for _, carrossel, _ in self._ativas.values():
            cache = getattr(carrossel, "cache_imgs", None)
            break

        if cache is None:
            return

        caminhos = []
        metade = self.CAPAS_POR_LINHA // 2

        for indice in range(ultima + 1, min(
                len(self.secoes), ultima + 1 + self.LINHAS_PRE_CARGA)):
            itens = self.secoes[indice][1]
            escolhidos = itens if len(itens) <= self.CAPAS_POR_LINHA else (
                list(itens[:metade + 1]) + list(itens[-metade:]))
            caminhos.extend(item[3] for item in escolhidos if item[3])

        cache.pre_carregar(caminhos)

    @property
    def carrosseis(self):
        return [c for _, c, _ in (
            self._ativas[i] for i in sorted(self._ativas))]

    def atualizar_favoritos(self, favoritos):
        for carrossel in self.carrosseis:
            if widget_existe(carrossel):
                carrossel.atualizar_favoritos(favoritos)

    def atualizar_selecao(self, *_):
        for carrossel in self.carrosseis:
            if widget_existe(carrossel):
                carrossel.atualizar_selecao()

    def _ao_destruir(self, event):
        if event.widget is not self:
            return

        deixar_de_observar_rolagem(self.viewport, self._ouvinte)
        cancelar_job(self, self._job_ajuste)
        self._job_ajuste = None

        for bloco, _, id_janela in list(self._ativas.values()):
            try:
                self.viewport.delete(id_janela)
                bloco.destroy()
            except tk.TclError:
                pass

        self._ativas.clear()

        if widget_existe(self.viewport):
            self.viewport._fim_virtual = None


# ---------- Janelas de coleções ----------

def _aplicar_estilo_janela(janela):
    janela.configure(bg=FUNDO_CARD)
    janela.resizable(False, False)


class JanelaColecoesItem(tk.Toplevel):
    """Marca/desmarca as coleções de UM item; também cria coleções novas."""

    def __init__(self, master, db, item, on_alterado):
        super().__init__(master)
        self.db = db
        self.item = item
        self.on_alterado = on_alterado
        self.vars = {}

        self.title(f"Coleções — {item[1]}")
        _aplicar_estilo_janela(self)
        self.transient(master)

        tk.Label(
            self, text=f"📁 Coleções de “{item[1]}”",
            bg=FUNDO_CARD, fg="white", font=("Segoe UI", 11, "bold"),
            wraplength=px(360), justify="left"
        ).pack(anchor="w", padx=16, pady=(14, 4))

        tk.Label(
            self, text="Marque onde este item deve aparecer.",
            bg=FUNDO_CARD, fg="#888888", font=("Segoe UI", 9)
        ).pack(anchor="w", padx=16, pady=(0, 8))

        moldura = tk.Frame(self, bg=FUNDO_CARD)
        moldura.pack(fill="both", expand=True, padx=16)

        self.canvas = tk.Canvas(
            moldura, bg=FUNDO_CARD, highlightthickness=0,
            width=px(360), height=px(190)
        )
        self.canvas._rolagem_vertical = True
        self.canvas.pack(fill="both", expand=True)
        self.lista = tk.Frame(self.canvas, bg=FUNDO_CARD)
        janela_id = self.canvas.create_window(
            (0, 0), window=self.lista, anchor="nw"
        )
        vincular_layout_scroll(self.canvas, self.lista, janela_id)
        instalar_roda_local(self)

        nova = tk.Frame(self, bg=FUNDO_CARD)
        nova.pack(fill="x", padx=16, pady=(10, 0))

        self.var_nova = tk.StringVar()
        entrada = tk.Entry(nova, textvariable=self.var_nova, width=28)
        entrada.pack(side="left", fill="x", expand=True)
        entrada.bind("<Return>", lambda e: self._criar())

        tk.Button(
            nova, text="＋ Nova coleção", command=self._criar,
            bg="#333", fg="white", bd=0, padx=8, pady=3,
            activebackground="#444", activeforeground="white",
            cursor="hand2"
        ).pack(side="left", padx=(8, 0))

        botoes = tk.Frame(self, bg=FUNDO_CARD)
        botoes.pack(fill="x", padx=16, pady=14)

        tk.Button(
            botoes, text="Salvar", command=self._salvar,
            bg=COR_DESTAQUE, fg="white", bd=0, padx=16, pady=5,
            font=("Segoe UI", 9, "bold"), activebackground="#b00710",
            activeforeground="white", cursor="hand2"
        ).pack(side="right")

        tk.Button(
            botoes, text="Cancelar", command=self.destroy,
            bg="#333", fg="white", bd=0, padx=12, pady=5,
            activebackground="#444", activeforeground="white",
            cursor="hand2"
        ).pack(side="right", padx=8)

        self.marcadas = {c for c, _ in db.colecoes_do_item(item[0])}
        self._montar_lista()
        self.bind("<Escape>", lambda e: self.destroy())
        entrada.focus_set()

    def _montar_lista(self):
        # Preserva marcações ainda não salvas ao recriar a lista.
        for colecao_id, var in self.vars.items():
            if var.get():
                self.marcadas.add(colecao_id)
            else:
                self.marcadas.discard(colecao_id)

        for widget in self.lista.winfo_children():
            widget.destroy()

        self.vars = {}
        colecoes = self.db.colecoes()

        if not colecoes:
            tk.Label(
                self.lista,
                text="Nenhuma coleção ainda. Crie a primeira abaixo.",
                bg=FUNDO_CARD, fg="#888888", font=("Segoe UI", 9)
            ).pack(anchor="w", pady=10)

        for colecao_id, nome, quantidade in colecoes:
            var = tk.BooleanVar(value=colecao_id in self.marcadas)
            self.vars[colecao_id] = var
            tk.Checkbutton(
                self.lista, text=f"{nome}  ({quantidade})", variable=var,
                bg=FUNDO_CARD, fg="white", selectcolor="#333333",
                activebackground=FUNDO_CARD, activeforeground="white",
                anchor="w", font=("Segoe UI", 10), cursor="hand2"
            ).pack(fill="x", anchor="w", pady=1)

    def _criar(self):
        nome = self.var_nova.get()

        if not nome.strip():
            return

        try:
            colecao_id = self.db.criar_colecao(nome)
        except ValueError as erro:
            messagebox.showwarning("Coleção", str(erro), parent=self)
            return
        except sqlite3.Error as erro:
            messagebox.showerror("Erro", str(erro), parent=self)
            return

        self.marcadas.add(colecao_id)
        self.var_nova.set("")
        self._montar_lista()
        self.on_alterado(salvou_itens=False)

    def _salvar(self):
        escolhidas = {c for c, var in self.vars.items() if var.get()}

        try:
            self.db.definir_colecoes_do_item(self.item[0], escolhidas)
        except sqlite3.Error as erro:
            messagebox.showerror("Erro ao salvar", str(erro), parent=self)
            return

        callback = self.on_alterado
        self.destroy()
        callback(salvou_itens=True)


class JanelaGerenciarColecoes(tk.Toplevel):
    """Criar, renomear, excluir e abrir coleções."""

    def __init__(self, master, db, on_alterado, on_abrir):
        super().__init__(master)
        self.db = db
        self.on_alterado = on_alterado
        self.on_abrir = on_abrir
        self.ids = []

        self.title("Gerenciar coleções")
        _aplicar_estilo_janela(self)
        self.transient(master)

        tk.Label(
            self, text="📁 Suas coleções", bg=FUNDO_CARD, fg="white",
            font=("Segoe UI", 11, "bold")
        ).pack(anchor="w", padx=16, pady=(14, 8))

        corpo = tk.Frame(self, bg=FUNDO_CARD)
        corpo.pack(fill="both", expand=True, padx=16)

        self.lista = tk.Listbox(
            corpo, width=38, height=12, bg="#1c1c1c", fg="white",
            selectbackground=COR_DESTAQUE, selectforeground="white",
            highlightthickness=0, bd=0, activestyle="none",
            font=("Segoe UI", 10), exportselection=False
        )
        self.lista.pack(side="left", fill="both", expand=True)
        self.lista.bind("<Double-Button-1>", lambda e: self._abrir())

        botoes = tk.Frame(corpo, bg=FUNDO_CARD)
        botoes.pack(side="left", fill="y", padx=(12, 0))

        for texto, comando in (
            ("＋ Nova…", self._nova),
            ("✏ Renomear…", self._renomear),
            ("🗑 Excluir", self._excluir),
            ("Abrir", self._abrir),
        ):
            tk.Button(
                botoes, text=texto, command=comando, width=12,
                bg="#333", fg="white", bd=0, pady=5,
                activebackground="#444", activeforeground="white",
                cursor="hand2"
            ).pack(pady=3)

        tk.Label(
            self,
            text="Excluir uma coleção não apaga os itens dela.",
            bg=FUNDO_CARD, fg="#888888", font=("Segoe UI", 8)
        ).pack(anchor="w", padx=16, pady=(8, 14))

        self._recarregar()
        self.bind("<Escape>", lambda e: self.destroy())

    def _recarregar(self, selecionar_id=None):
        self.lista.delete(0, tk.END)
        self.ids = []

        for colecao_id, nome, quantidade in self.db.colecoes():
            self.ids.append(colecao_id)
            self.lista.insert(
                tk.END,
                f"{nome}   ·   {quantidade} item(ns)"
            )

        if selecionar_id in self.ids:
            self.lista.selection_set(self.ids.index(selecionar_id))

    def _selecionada(self):
        selecao = self.lista.curselection()

        if not selecao:
            messagebox.showinfo(
                "Coleções", "Selecione uma coleção na lista.", parent=self
            )
            return None

        return self.ids[selecao[0]]

    def _nova(self):
        nome = simpledialog.askstring(
            "Nova coleção", "Nome da coleção:", parent=self
        )

        if nome is None:
            return

        try:
            colecao_id = self.db.criar_colecao(nome)
        except ValueError as erro:
            messagebox.showwarning("Coleção", str(erro), parent=self)
            return

        self._recarregar(colecao_id)
        self.on_alterado()

    def _renomear(self):
        colecao_id = self._selecionada()

        if colecao_id is None:
            return

        atual = self.db.obter_colecao(colecao_id)[1]
        nome = simpledialog.askstring(
            "Renomear coleção", "Novo nome:", initialvalue=atual, parent=self
        )

        if nome is None:
            return

        try:
            self.db.renomear_colecao(colecao_id, nome)
        except ValueError as erro:
            messagebox.showwarning("Coleção", str(erro), parent=self)
            return

        self._recarregar(colecao_id)
        self.on_alterado()

    def _excluir(self):
        colecao_id = self._selecionada()

        if colecao_id is None:
            return

        nome = self.db.obter_colecao(colecao_id)[1]

        if not messagebox.askyesno(
            "Excluir coleção",
            f"Excluir a coleção “{nome}”?\n"
            "(Os itens NÃO serão removidos do catálogo)",
            parent=self
        ):
            return

        self.db.excluir_colecao(colecao_id)
        self._recarregar()
        self.on_alterado()

    def _abrir(self):
        colecao_id = self._selecionada()

        if colecao_id is None:
            return

        callback = self.on_abrir
        self.destroy()
        callback(colecao_id)


# ---------- Transição entre telas ----------

class TransicaoTela:
    """
    Fade out -> troca de conteúdo -> fade in.

    O Tk não tem opacidade por widget. Para simular o fade, uma janela
    "cortina" sem borda, da cor do fundo, é posicionada sobre a área de
    conteúdo e só o -alpha dela é animado:

        alpha 0 -> 1   o conteúdo antigo escurece
        (troca o conteúdo, escondido pela cortina)
        alpha 1 -> 0   o conteúdo novo aparece

    Usa o relógio (e não um número fixo de passos), então a duração é a
    mesma em máquinas lentas. Se a plataforma não suportar -alpha, a
    troca acontece direto, sem efeito.
    """

    INTERVALO_MS = 15
    ESPERA_LAYOUT_MS = 30   # tempo p/ o Tk terminar layout e rolagem

    def __init__(self, root, area):
        self.root = root
        self.area = area        # widget cuja região a cortina cobre
        self.cortina = None
        self.job = None
        self.ocupada = False
        self.suportado = FADE_ATIVO and self._alpha_suportado()

    def _alpha_suportado(self):
        try:
            self.root.attributes("-alpha")
            return True
        except tk.TclError:
            return False

    def _pode_animar(self):
        if (
            not self.suportado or self.ocupada
            or not CONFIG_ANIM.ativo("anim_transicoes")
        ):
            return False

        try:
            return bool(
                self.root.winfo_viewable()
                and self.root.state() != "iconic"
                and self.area.winfo_width() > 1
                and self.area.winfo_height() > 1
            )
        except tk.TclError:
            return False

    def _obter_cortina(self):
        if self.cortina is not None and widget_existe(self.cortina):
            return self.cortina

        cortina = tk.Toplevel(self.root)
        cortina.withdraw()
        cortina.overrideredirect(True)
        cortina.configure(bg=FUNDO)
        cortina.attributes("-alpha", 0.0)
        cortina.transient(self.root)

        self.cortina = cortina
        return cortina

    def _posicionar(self, cortina):
        cortina.geometry(
            f"{self.area.winfo_width()}x{self.area.winfo_height()}"
            f"+{self.area.winfo_rootx()}+{self.area.winfo_rooty()}"
        )

    def executar(self, acao):
        """Roda `acao` (que troca o conteúdo) entre o fade out e o fade in."""
        if not self._pode_animar():
            acao()
            return

        try:
            cortina = self._obter_cortina()
            self._posicionar(cortina)
            cortina.attributes("-alpha", 0.0)
            cortina.deiconify()
            cortina.lift()
        except tk.TclError:
            self.suportado = False
            acao()
            return

        self.ocupada = True
        self._animar(
            0.0, 1.0, FADE_SAIDA_MS, lambda: self._trocar(acao)
        )

    def _trocar(self, acao):
        try:
            acao()
        finally:
            # Dá tempo ao Tk de concluir layout, scrollregion e a
            # restauração da rolagem antes de revelar a tela nova.
            self.job = self.root.after(self.ESPERA_LAYOUT_MS, self._revelar)

    def _revelar(self):
        self.job = None
        self._animar(1.0, 0.0, FADE_ENTRADA_MS, self._finalizar)

    def _finalizar(self):
        self.ocupada = False

        try:
            if self.cortina is not None and widget_existe(self.cortina):
                self.cortina.attributes("-alpha", 0.0)
                self.cortina.withdraw()

            # Se o usuário clicou na cortina durante o efeito, devolve o foco.
            foco = self.root.focus_displayof()

            if foco is not None and foco.winfo_toplevel() is self.cortina:
                self.root.focus_force()
        except Exception:
            pass

    def _animar(self, de, para, duracao_ms, ao_terminar):
        inicio = time.monotonic()

        def passo():
            self.job = None

            if self.cortina is None or not widget_existe(self.cortina):
                self.ocupada = False
                return

            t = min(1.0, (time.monotonic() - inicio) * 1000 / duracao_ms)
            ease = 0.5 - 0.5 * math.cos(math.pi * t)

            try:
                self.cortina.attributes(
                    "-alpha", max(0.0, min(1.0, de + (para - de) * ease))
                )
            except tk.TclError:
                self.ocupada = False
                return

            if t < 1.0:
                self.job = self.root.after(self.INTERVALO_MS, passo)
            else:
                ao_terminar()

        passo()

    def cancelar(self):
        cancelar_job(self.root, self.job)
        self.job = None
        self.ocupada = False


# ---------- Aplicativo ----------

class App:
    def __init__(self, root):
        self.root = root
        self.root.title("Netflix de Arquivos")
        largura, altura = px(1280), px(720)
        largura = min(largura, int(self.root.winfo_screenwidth() * 0.92))
        altura = min(altura, int(self.root.winfo_screenheight() * 0.88))
        self.root.geometry(f"{largura}x{altura}")
        self.root.configure(bg=FUNDO)

        aplicar_tema_base(self.root)
        self.db = BancoCatalogo()
        CONFIG_ANIM.vincular(self.db)
        self.notificador = Notificador(self.root)
        self.cache_fotos = CacheFotos()

        self.popup_sugestoes = None
        self.janela_pastas_nao_cadastradas = None

        # Navegação: filtros cumulativos, ordenação e modo de visualização
        # (o modo é a única parte persistida, no próprio SQLite).
        self.filtros = FiltrosNavegacao()
        self.ordem = ORDEM_PADRAO
        self._semente = random.randrange(1 << 30)
        self._home_visivel = False       # a tela atual é a biblioteca completa?
        self._estado_inicio = None       # (modo, rolagem, semente) ao sair dela
        self._semente_home = self._semente
        self.modo_visual = self._ler_modo_salvo()
        self.painel_filtros_aberto = False
        self._mapa_colecoes = {}
        self._opcoes_participantes = []
        self._favoritos = set()
        self._atualizadores_favorito = []
        self._atualizadores_selecao = []
        self._modo_selecao = False
        self._selecao = set()
        self._ids_visiveis = []
        self._aviso_desfazer = None
        self._job_aviso_desfazer = None
        self._backup_rodando = False
        self.acoes = AcoesItem(
            eh_favorito=lambda item_id: item_id in self._favoritos,
            alternar_favorito=self.alternar_favorito,
            abrir_colecoes=self.abrir_dialogo_colecoes_item,
            menu_contexto=self.mostrar_menu_item
        )
        self.acoes.modo_selecao = lambda: self._modo_selecao
        self.acoes.esta_selecionado = lambda item_id: item_id in self._selecao

        self._job_scroll_final = None
        self._job_busca = None
        self._geracao_tela = 0
        self._token_tela = 0
        self._tipo_tela = "lista"
        self._termo_atual = None
        self._item_detalhes = None
        self._pasta_detalhes_idx = None

        instalar_roda_local(self.root)
        self.root.protocol("WM_DELETE_WINDOW", self.fechar)

        self._montar_topo()
        self._montar_barra_navegacao()
        self._montar_filtros_classificacao()

        if not PIL_DISPONIVEL:
            tk.Label(
                self.root,
                text="⚠ Pillow não instalado — rode: pip install Pillow",
                bg="#2b2b00", fg="#ffcc00", font=("Segoe UI", 9)
            ).pack(side="bottom", fill="x")

        self._montar_area_scroll()
        self.transicao = TransicaoTela(self.root, self.canvas)
        self._atualizar_opcoes_filtros()
        self._sincronizar_controles()
        self.carregar_grid(self.db.todos())

    # A classificação ativa vive em self.filtros; o nome antigo continua
    # valendo para o código que já o usava.
    @property
    def filtro_classificacao_ativo(self):
        return self.filtros.classificacao

    @filtro_classificacao_ativo.setter
    def filtro_classificacao_ativo(self, valor):
        self.filtros.classificacao = valor

    def _ler_modo_salvo(self):
        modo = self.db.obter_preferencia(PREFERENCIA_MODO, MODO_CARROSSEIS)

        if modo not in {m for m, _ in MODOS_VISUAIS}:
            return MODO_CARROSSEIS

        return modo

    def fechar(self):
        self._fechar_sugestoes()
        cancelar_job(self.root, self._job_scroll_final)
        cancelar_job(self.root, self._job_busca)
        self.transicao.cancelar()

        janela = self.janela_pastas_nao_cadastradas

        if janela is not None and widget_existe(janela):
            janela.fechar()

        try:
            self.db.fechar()
        finally:
            self.root.destroy()

    def _montar_topo(self):
        frame = tk.Frame(self.root, bg=FUNDO, padx=15, pady=12)
        frame.pack(fill="x")

        # O título é o atalho para o início (substitui o antigo botão).
        self.btn_titulo = tk.Button(
            frame, text="🎬 Netflix de Arquivos",
            command=self.voltar_lista_completa,
            bg=FUNDO, fg="#e50914", activebackground=FUNDO,
            activeforeground="#ff4a54", bd=0, highlightthickness=0,
            font=("Segoe UI", 18, "bold"), cursor="hand2", padx=0, pady=0
        )
        self.btn_titulo.pack(side="left")

        tk.Button(
            frame, text="＋ Adicionar",
            command=self.abrir_cadastro,
            bg="#e50914", fg="white", activebackground="#b00710",
            bd=0, font=("Segoe UI", 10, "bold"), padx=12, pady=6
        ).pack(side="right")

        tk.Button(
            frame, text="🧭 Cadastro guiado",
            command=self.abrir_assistente,
            bg="#262626", fg="white", activebackground="#3a3a3a",
            activeforeground="white", bd=0, font=("Segoe UI", 10, "bold"),
            padx=12, pady=6, cursor="hand2"
        ).pack(side="right", padx=(0, 8))

        self.var_busca = tk.StringVar()
        self.entry_busca = tk.Entry(
            frame, textvariable=self.var_busca,
            font=("Segoe UI", 11), width=35
        )
        self.entry_busca.pack(side="right", padx=10)

        self.entry_busca.bind("<KeyRelease>", self._ao_digitar_busca)
        self.entry_busca.bind(
            "<FocusOut>",
            lambda e: self.root.after(150, self._fechar_sugestoes)
        )
        self.entry_busca.bind(
            "<Escape>", lambda e: self._fechar_sugestoes()
        )

        tk.Label(
            frame, text="🔎", bg=FUNDO, fg="white",
            font=("Segoe UI", 12)
        ).pack(side="right")

        # Linha separada para não apertar a busca nem o botão Adicionar.
        ferramentas = tk.Frame(self.root, bg=FUNDO)
        ferramentas.pack(fill="x", padx=15, pady=(0, 8))
        self.frame_ferramentas = ferramentas

        tk.Button(
            ferramentas,
            text="Localizar pastas não cadastradas",
            command=self.abrir_localizador_pastas,
            bg="#262626", fg="white",
            activebackground="#3a3a3a", activeforeground="white",
            bd=0, font=("Segoe UI", 9, "bold"),
            padx=12, pady=6, cursor="hand2"
        ).pack(side="left")

        tk.Button(
            ferramentas,
            text="📂 Importar pasta",
            command=self.abrir_importador_pasta,
            bg="#262626", fg="white",
            activebackground="#3a3a3a", activeforeground="white",
            bd=0, font=("Segoe UI", 9, "bold"),
            padx=12, pady=6, cursor="hand2"
        ).pack(side="left", padx=(8, 0))

        tk.Button(
            ferramentas,
            text="🎞 Importar biblioteca",
            command=self.abrir_importador_biblioteca,
            bg="#262626", fg="white",
            activebackground="#3a3a3a", activeforeground="white",
            bd=0, font=("Segoe UI", 9, "bold"),
            padx=12, pady=6, cursor="hand2"
        ).pack(side="left", padx=(8, 0))

        self.btn_selecao = tk.Button(
            ferramentas, text="☑ Selecionar",
            command=self.alternar_modo_selecao,
            bg="#262626", fg="white",
            activebackground="#3a3a3a", activeforeground="white",
            bd=0, font=("Segoe UI", 9, "bold"),
            padx=12, pady=6, cursor="hand2"
        )
        self.btn_selecao.pack(side="left", padx=(8, 0))

        self.btn_dados = tk.Button(
            ferramentas, text="🛟 Dados ▾",
            command=self._mostrar_menu_dados,
            bg="#262626", fg="white",
            activebackground="#3a3a3a", activeforeground="white",
            bd=0, font=("Segoe UI", 9, "bold"),
            padx=12, pady=6, cursor="hand2"
        )
        self.btn_dados.pack(side="left", padx=(8, 0))

    # ----- seleção múltipla e edição em lote -----

    def _montar_barra_selecao(self):
        barra = tk.Frame(self.root, bg="#2a0a0c")
        self.frame_selecao = barra
        self.lbl_selecao = tk.Label(
            barra, text="", bg="#2a0a0c", fg="white",
            font=("Segoe UI", 10, "bold")
        )
        self.lbl_selecao.pack(side="left", padx=12, pady=6)
        botao = dict(
            bg="#3a1215", fg="white", activebackground="#5a1a1f",
            activeforeground="white", bd=0, font=("Segoe UI", 9, "bold"),
            padx=10, pady=4, cursor="hand2"
        )
        tk.Button(barra, text="Selecionar todos (visíveis)",
                  command=self.selecionar_todos_visiveis, **botao
                  ).pack(side="left", padx=4)
        tk.Button(barra, text="Limpar seleção",
                  command=self.limpar_selecao, **botao
                  ).pack(side="left", padx=4)
        self.btn_editar_lote = tk.Button(
            barra, text="✏ Editar em lote...",
            command=self.abrir_edicao_lote, **botao)
        self.btn_editar_lote.pack(side="left", padx=4)
        tk.Button(barra, text="Sair da seleção",
                  command=lambda: self.alternar_modo_selecao(False), **botao
                  ).pack(side="right", padx=12)

    def alternar_modo_selecao(self, ativo=None):
        ativo = (not self._modo_selecao) if ativo is None else ativo

        if ativo == self._modo_selecao:
            return

        self._modo_selecao = ativo

        if not hasattr(self, "frame_selecao"):
            self._montar_barra_selecao()

        if ativo:
            self.frame_selecao.pack(fill="x", padx=15, pady=(0, 6),
                                    after=self.frame_ordem)
            self.btn_selecao.configure(bg=COR_DESTAQUE)
        else:
            self._selecao.clear()
            self.frame_selecao.pack_forget()
            self.btn_selecao.configure(bg="#262626")

        self._atualizar_barra_selecao()
        self._atualizar_marcas_selecao()

    def _atualizar_barra_selecao(self):
        if hasattr(self, "lbl_selecao"):
            total = len(self._selecao)
            self.lbl_selecao.configure(
                text=f"{total} item(ns) selecionado(s) — clique nos itens "
                     "para marcar/desmarcar")
            self.btn_editar_lote.configure(
                state="normal" if total else "disabled")

    def _atualizar_marcas_selecao(self):
        for atualizar in list(self._atualizadores_selecao):
            try:
                atualizar()
            except tk.TclError:
                pass

    def _clique_item(self, item):
        """Clique num item: abre detalhes, ou marca/desmarca na seleção."""
        if not self._modo_selecao:
            self.ver_detalhes(item)
            return

        if item[0] in self._selecao:
            self._selecao.discard(item[0])
        else:
            self._selecao.add(item[0])

        self._atualizar_barra_selecao()
        self._atualizar_marcas_selecao()

    def selecionar_todos_visiveis(self):
        self._selecao.update(self._ids_visiveis)
        self._atualizar_barra_selecao()
        self._atualizar_marcas_selecao()

    def limpar_selecao(self):
        self._selecao.clear()
        self._atualizar_barra_selecao()
        self._atualizar_marcas_selecao()

    def abrir_edicao_lote(self):
        if not self._selecao:
            return

        def concluido(resultado):
            notificar(
                f"{resultado['alterados']} de {resultado['afetados']} "
                "item(ns) alterados.", "ok", chave="lote")
            self._atualizar_filtros_disponiveis()
            self._recarregar_tela_atual(fade=False, preservar_scroll=True)

        JanelaEdicaoLote(
            self.root, self.db, sorted(self._selecao), concluido)

    def tarefas_de_inicio(self):
        """Manutenção leve após a abertura: lixeira antiga e backup periódico."""
        try:
            self.db.limpar_lixeira_antiga()
        except sqlite3.Error:
            pass

        self._iniciar_backup_automatico()

    def _mostrar_menu_dados(self):
        menu = self._novo_menu()
        menu.add_command(label="💾 Backup e restauração…",
                         command=self.abrir_backup)
        menu.add_command(label="🗑 Lixeira (desfazer exclusões)…",
                         command=self.abrir_lixeira)
        menu.add_command(label="🎞 Animações…",
                         command=self.abrir_config_animacoes)
        menu.add_command(label="🔑 Chave do TMDB…",
                         command=self.abrir_chave_tmdb)

        try:
            menu.tk_popup(
                self.btn_dados.winfo_rootx(),
                self.btn_dados.winfo_rooty() + self.btn_dados.winfo_height())
        finally:
            menu.grab_release()

    def abrir_chave_tmdb(self):
        janela = getattr(self, "_janela_chave_tmdb", None)

        if janela is not None and widget_existe(janela):
            janela.lift()
            janela.focus_force()
            return

        self._janela_chave_tmdb = JanelaChaveTmdb(self.root, self.db)

    def abrir_config_animacoes(self):
        janela = getattr(self, "_janela_animacoes", None)

        if janela is not None and widget_existe(janela):
            janela.lift()
            janela.focus_force()
            return

        self._janela_animacoes = JanelaAnimacoes(self.root)

    def organizar_arquivos(self, item):
        self._fechar_sugestoes()
        item_id = item[0]
        fracao = capturar_scroll(self.canvas)
        pasta = self._pasta_detalhes_idx

        def concluido():
            atualizado = self.db.obter_card(item_id)

            if atualizado:
                self.ver_detalhes(
                    atualizado, fracao_scroll=fracao, pasta_idx=pasta,
                    fade=False)

        JanelaOrganizarArquivos(self.root, self.db, item_id, concluido)

    def abrir_importador_biblioteca(self, pasta_inicial=None):
        self._fechar_sugestoes()

        def terminou(colecao_id):
            self._atualizar_filtros_disponiveis()

            if colecao_id is not None:
                self.abrir_colecao(colecao_id)
            else:
                self.recarregar()

        JanelaImportarBiblioteca(
            self.root, self.db, terminou, pasta_inicial=pasta_inicial)

    def abrir_importador_pasta(self, pasta_inicial=None):
        self._fechar_sugestoes()
        JanelaImportarPasta(
            self.root, self.db, self._depois_da_importacao,
            pasta_inicial=pasta_inicial
        )

    def _depois_da_importacao(self, grupos, nome, raiz):
        total = sum(len(a) for _, a in grupos)

        def escolhido(destino_id):
            if destino_id is None:
                JanelaCadastro(
                    self.root, self.db,
                    lambda: self._apos_salvar_item(),
                    None, grupos_iniciais=grupos, nome_inicial=nome
                )
                return

            linha = self.db.obter_card(destino_id)
            atuais = decodificar_grupos(linha[2]) if linha else []
            mesclados, adicionados, ignorados = mesclar_grupos(atuais, grupos)

            try:
                self.db.atualizar_arquivos(
                    destino_id, codificar_grupos(mesclados)
                )
            except sqlite3.Error as erro:
                messagebox.showerror("Erro ao importar", str(erro))
                return

            notificar(
                f"{adicionados} arquivo(s) adicionados a «{linha[1]}»."
                + (f" {len(ignorados)} já existiam e foram ignorados."
                   if ignorados else ""), "ok", chave="importacao")
            self._apos_salvar_item(item_id=destino_id, editando=True)

        JanelaDestinoImportacao(self.root, self.db, nome, total, escolhido)

    def abrir_localizador_pastas(self):
        self._fechar_sugestoes()

        janela = self.janela_pastas_nao_cadastradas

        if janela is not None and widget_existe(janela):
            janela.deiconify()
            janela.lift()
            janela.focus_set()
            return

        self.janela_pastas_nao_cadastradas = (
            JanelaPastasNaoCadastradas(self.root, self.db)
        )

    # ----- barra de navegação, ordenação e filtros -----

    ROTULOS_TODOS = {
        "genero": "Todos os gêneros",
        "participante": "Todos os participantes",
        "classificacao": "Todas as classificações",
        "colecao": "Todas as coleções",
    }

    def _montar_barra_navegacao(self):
        estilo = ttk.Style(self.root)
        estilo.configure(
            "Nav.TCombobox", fieldbackground="#1c1c1c", background="#262626",
            foreground="white", arrowcolor="white",
            selectbackground="#1c1c1c", selectforeground="white"
        )
        estilo.map(
            "Nav.TCombobox",
            fieldbackground=[("readonly", "#1c1c1c")],
            foreground=[("readonly", "white")],
            selectbackground=[("readonly", "#1c1c1c")],
            selectforeground=[("readonly", "white")]
        )
        self.root.option_add("*TCombobox*Listbox.background", "#1c1c1c")
        self.root.option_add("*TCombobox*Listbox.foreground", "white")
        self.root.option_add(
            "*TCombobox*Listbox.selectBackground", COR_DESTAQUE
        )
        self.root.option_add("*TCombobox*Listbox.selectForeground", "white")

        botao = dict(
            bg="#262626", fg="white", activebackground="#3a3a3a",
            activeforeground="white", bd=0, font=("Segoe UI", 9, "bold"),
            padx=12, pady=6, cursor="hand2"
        )

        # Linha de ferramentas: atalhos de navegação e modo de exibição.
        barra = self.frame_ferramentas

        self.btn_nav_favoritos = tk.Button(
            barra, text="♥ Favoritos",
            command=self.alternar_filtro_favoritos, **botao
        )
        self.btn_nav_favoritos.pack(side="left", padx=(8, 0))

        self.btn_nav_colecoes = tk.Button(
            barra, text="📁 Coleções ▾",
            command=self._mostrar_menu_colecoes, **botao
        )
        self.btn_nav_colecoes.pack(side="left", padx=(8, 0))

        segmento = tk.Frame(barra, bg=FUNDO)
        segmento.pack(side="right")
        self.botoes_modo = {}

        for modo, rotulo in MODOS_VISUAIS:
            btn = tk.Button(
                segmento, text=rotulo,
                command=lambda m=modo: self.definir_modo_visual(m),
                **botao
            )
            btn.pack(side="left", padx=1)
            self.botoes_modo[modo] = btn

        tk.Label(
            barra, text="Visualização:", bg=FUNDO, fg=COR_APAGADA,
            font=("Segoe UI", 9)
        ).pack(side="right", padx=(0, 8))

        # Linha de ordenação, contagem e painel de filtros.
        self.frame_ordem = tk.Frame(self.root, bg=FUNDO)
        self.frame_ordem.pack(fill="x", padx=15, pady=(0, 8))

        tk.Label(
            self.frame_ordem, text="Ordenar:", bg=FUNDO, fg=COR_APAGADA,
            font=("Segoe UI", 9)
        ).pack(side="left")

        self.var_ordem = tk.StringVar()
        self.combo_ordem = ttk.Combobox(
            self.frame_ordem, textvariable=self.var_ordem, state="readonly",
            values=[rotulo for _, rotulo in ORDENACOES], width=26,
            style="Nav.TCombobox"
        )
        self.combo_ordem.pack(side="left", padx=(6, 6))
        self.combo_ordem.bind("<<ComboboxSelected>>", self._ao_escolher_ordem)

        self.btn_sortear = tk.Button(
            self.frame_ordem, text="🎲 Sortear de novo",
            command=self._sortear_novamente, **botao
        )

        self.btn_filtros = tk.Button(
            self.frame_ordem, text="⚙ Filtros ▾",
            command=self._alternar_painel_filtros, **botao
        )
        self.btn_filtros.pack(side="left", padx=(4, 0))

        self.btn_limpar = tk.Button(
            self.frame_ordem, text="✕ Limpar filtros",
            command=self.limpar_filtros, **botao
        )
        self.btn_limpar.pack(side="right")

        self.lbl_contagem = tk.Label(
            self.frame_ordem, text="", bg=FUNDO, fg="#cccccc",
            font=("Segoe UI", 9, "bold")
        )
        self.lbl_contagem.pack(side="right", padx=12)

        # Painel de filtros (recolhido por padrão).
        self.frame_painel = tk.Frame(self.root, bg=FUNDO)
        self.frame_painel.pack(fill="x", padx=15)
        self.painel_interno = tk.Frame(
            self.frame_painel, bg=FUNDO_CARD, padx=10, pady=8
        )

        self.var_filtro = {}
        self.combo_filtro = {}
        campos = (
            ("genero", "Gênero", "readonly"),
            ("participante", "Participante (digite)", "normal"),
            ("classificacao", "Classificação", "readonly"),
            ("acesso", "Estado de acesso", "readonly"),
            ("favoritos", "Favoritos", "readonly"),
            ("colecao", "Coleção", "readonly"),
        )

        for coluna, (chave, titulo, modo) in enumerate(campos):
            self.painel_interno.grid_columnconfigure(
                coluna, weight=1, uniform="filtro"
            )
            tk.Label(
                self.painel_interno, text=titulo, bg=FUNDO_CARD,
                fg=COR_APAGADA, font=("Segoe UI", 8), anchor="w"
            ).grid(row=0, column=coluna, sticky="w", padx=4)

            self.var_filtro[chave] = tk.StringVar()
            combo = ttk.Combobox(
                self.painel_interno, textvariable=self.var_filtro[chave],
                state=modo, width=16, style="Nav.TCombobox"
            )
            combo.grid(row=1, column=coluna, sticky="ew", padx=4)
            combo.bind(
                "<<ComboboxSelected>>",
                lambda e, c=chave: self._ao_escolher_filtro(c)
            )
            self.combo_filtro[chave] = combo

        self.combo_filtro["acesso"]["values"] = [r for _, r in OPCOES_ACESSO]
        self.combo_filtro["favoritos"]["values"] = [
            r for _, r in OPCOES_FAVORITOS
        ]

        participante = self.combo_filtro["participante"]
        participante.bind("<KeyRelease>", self._ao_digitar_participante)
        participante.bind(
            "<Return>", lambda e: self._aplicar_participante_digitado()
        )

        # Filtros ativos (aparece só quando há algum).
        self.frame_chips = tk.Frame(self.root, bg=FUNDO)
        self.frame_chips.pack(fill="x", padx=15)

    @staticmethod
    def _plural(n, singular, plural):
        return f"{n} {singular if n == 1 else plural}"

    def _alternar_painel_filtros(self):
        self.painel_filtros_aberto = not self.painel_filtros_aberto

        if self.painel_filtros_aberto:
            self.painel_interno.pack(fill="x", pady=(0, 8))
        else:
            self.painel_interno.pack_forget()

        self._sincronizar_controles()

    def _rotulo_ordem(self, chave=None):
        chave = chave or self.ordem
        return dict(ORDENACOES).get(chave, dict(ORDENACOES)[ORDEM_PADRAO])

    def _renovar_semente(self):
        self._semente = random.randrange(1 << 30)

    def _atualizar_opcoes_filtros(self):
        """Recarrega as listas dos seletores e descarta seleções inválidas."""
        f = self.filtros

        generos = self.db.generos_unicos()
        participantes = self.db.participantes_por_nome()
        classificacoes = self.db.classificacoes_unicas()
        colecoes = self.db.colecoes()

        self._opcoes_participantes = participantes
        self._mapa_colecoes = {nome: cid for cid, nome, _ in colecoes}

        self.combo_filtro["genero"]["values"] = (
            [self.ROTULOS_TODOS["genero"]] + generos
        )
        self.combo_filtro["participante"]["values"] = (
            [self.ROTULOS_TODOS["participante"]] + participantes
        )
        self.combo_filtro["classificacao"]["values"] = (
            [self.ROTULOS_TODOS["classificacao"]] + classificacoes
        )
        self.combo_filtro["colecao"]["values"] = (
            [self.ROTULOS_TODOS["colecao"]] + [n for _, n, _ in colecoes]
        )

        if f.genero and normalizar_texto(f.genero) not in {
            normalizar_texto(g) for g in generos
        }:
            f.genero = None

        if f.participante and normalizar_texto(f.participante) not in {
            normalizar_texto(p) for p in participantes
        }:
            f.participante = None

        if f.classificacao and chave_classificacao(f.classificacao) not in {
            chave_classificacao(c) for c in classificacoes
        }:
            f.classificacao = None

        if f.colecao_id is not None and f.colecao_id not in {
            cid for cid, _, _ in colecoes
        }:
            f.colecao_id = None

    def _sincronizar_controles(self):
        """Reflete o estado (filtros, ordem, modo) em todos os controles."""
        f = self.filtros
        rotulos = self.ROTULOS_TODOS

        self.var_filtro["genero"].set(f.genero or rotulos["genero"])
        self.var_filtro["participante"].set(
            f.participante or rotulos["participante"]
        )
        self.var_filtro["classificacao"].set(
            f.classificacao or rotulos["classificacao"]
        )
        self.var_filtro["acesso"].set(dict(OPCOES_ACESSO)[f.acesso])
        self.var_filtro["favoritos"].set(
            dict(OPCOES_FAVORITOS)["favoritos" if f.so_favoritos else "todos"]
        )

        nome_colecao = None

        if f.colecao_id is not None:
            colecao = self.db.obter_colecao(f.colecao_id)
            nome_colecao = colecao[1] if colecao else None

        self.var_filtro["colecao"].set(nome_colecao or rotulos["colecao"])
        self.var_ordem.set(self._rotulo_ordem())

        if self.ordem == "aleatoria":
            if not self.btn_sortear.winfo_ismapped():
                self.btn_sortear.pack(side="left", after=self.combo_ordem)
        else:
            self.btn_sortear.pack_forget()

        quantidade = len(f.ativos())
        self.btn_filtros.configure(
            text=(
                "⚙ Filtros"
                + (f" ({quantidade})" if quantidade else "")
                + (" ▴" if self.painel_filtros_aberto else " ▾")
            ),
            bg=COR_DESTAQUE if quantidade else "#262626",
            activebackground="#b00710" if quantidade else "#3a3a3a"
        )
        self.btn_limpar.configure(
            state="normal" if quantidade else "disabled",
            fg="white" if quantidade else "#666666"
        )
        self.btn_nav_favoritos.configure(
            bg=COR_DESTAQUE if f.so_favoritos else "#262626",
            activebackground="#b00710" if f.so_favoritos else "#3a3a3a"
        )
        self.btn_nav_colecoes.configure(
            bg=COR_DESTAQUE if f.colecao_id is not None else "#262626",
            activebackground=(
                "#b00710" if f.colecao_id is not None else "#3a3a3a"
            )
        )

        for modo, btn in self.botoes_modo.items():
            ativo = modo == self.modo_visual
            btn.configure(
                bg=COR_DESTAQUE if ativo else "#262626",
                activebackground="#b00710" if ativo else "#3a3a3a"
            )

        self._reconstruir_chips(nome_colecao)

    def _reconstruir_chips(self, nome_colecao):
        for widget in self.frame_chips.winfo_children():
            widget.destroy()

        f = self.filtros
        chips = []
        termo = self.var_busca.get().strip()

        if termo:
            chips.append((f"Busca: {termo}", self._remover_busca))

        if f.genero:
            chips.append((
                f"Gênero: {f.genero}", lambda: self._remover_filtro("genero")
            ))

        if f.participante:
            chips.append((
                f"Participante: {f.participante}",
                lambda: self._remover_filtro("participante")
            ))

        if f.classificacao:
            chips.append((
                f"Classificação: {f.classificacao}",
                lambda: self._remover_filtro("classificacao")
            ))

        if f.acesso != ACESSO_TODOS:
            chips.append((
                f"Acesso: {dict(OPCOES_ACESSO)[f.acesso]}",
                lambda: self._remover_filtro("acesso")
            ))

        if f.so_favoritos:
            chips.append((
                "♥ Somente favoritos",
                lambda: self._remover_filtro("favoritos")
            ))

        if f.colecao_id is not None and nome_colecao:
            chips.append((
                f"📁 {nome_colecao}", lambda: self._remover_filtro("colecao")
            ))

        if not chips:
            return

        tk.Label(
            self.frame_chips, text="Ativos:", bg=FUNDO, fg=COR_APAGADA,
            font=("Segoe UI", 8)
        ).pack(side="left", padx=(0, 6), pady=(0, 8))

        for texto, comando in chips:
            tk.Button(
                self.frame_chips, text=f"{texto}  ✕", command=comando,
                bg="#3a1215", fg="#ffd9db", activebackground="#5a1a1f",
                activeforeground="white", bd=0, padx=8, pady=2,
                font=("Segoe UI", 8, "bold"), cursor="hand2"
            ).pack(side="left", padx=(0, 6), pady=(0, 8))

    def _ao_mudar_navegacao(
        self, fade=False, preservar_scroll=False, renovar=True
    ):
        """Qualquer mudança de filtro/ordem: atualiza controles e tela."""
        self._fechar_sugestoes()

        if renovar:
            self._renovar_semente()

        self._atualizar_filtros_classificacao()
        self._sincronizar_controles()
        self._recarregar_tela_atual(fade, preservar_scroll)

    def _recarregar_tela_atual(self, fade=False, preservar_scroll=True):
        """Refaz a lista atual (busca ou resultados de tag) sem perder o contexto."""
        if self._tipo_tela == "termo" and self._termo_atual:
            self.mostrar_resultados_termo(
                self._termo_atual,
                self.db.buscar_por_termo_exato(self._termo_atual),
                fade=fade, preservar_scroll=preservar_scroll
            )
        else:
            self.recarregar(fade=fade, preservar_scroll=preservar_scroll)

    def _redesenhar_tela_atual(self):
        """Atualiza a tela exibida (inclusive detalhes) mantendo a rolagem."""
        if self._tipo_tela == "detalhes" and self._item_detalhes is not None:
            item = self.db.obter_card(self._item_detalhes)

            if item:
                self.ver_detalhes(
                    item, fracao_scroll=capturar_scroll(self.canvas),
                    pasta_idx=self._pasta_detalhes_idx, fade=False
                )
                return

        self._recarregar_tela_atual(fade=False, preservar_scroll=True)

    def _ao_escolher_ordem(self, event=None):
        rotulo = self.var_ordem.get()
        self.ordem = next(
            (chave for chave, r in ORDENACOES if r == rotulo), ORDEM_PADRAO
        )
        self._ao_mudar_navegacao()

    def _sortear_novamente(self):
        self._ao_mudar_navegacao()

    def _ao_escolher_filtro(self, chave, event=None):
        valor = self.var_filtro[chave].get()
        f = self.filtros
        todos = valor == self.ROTULOS_TODOS.get(chave)

        if chave == "genero":
            f.genero = None if todos else valor
        elif chave == "participante":
            f.participante = None if todos else valor
        elif chave == "classificacao":
            f.classificacao = None if todos else valor
        elif chave == "acesso":
            f.acesso = next(
                (k for k, r in OPCOES_ACESSO if r == valor), ACESSO_TODOS
            )
        elif chave == "favoritos":
            f.so_favoritos = valor == dict(OPCOES_FAVORITOS)["favoritos"]
        elif chave == "colecao":
            f.colecao_id = None if todos else self._mapa_colecoes.get(valor)

        self._ao_mudar_navegacao()

    def _ao_digitar_participante(self, event):
        if event.keysym in {
            "Return", "KP_Enter", "Up", "Down", "Left", "Right",
            "Escape", "Tab", "Shift_L", "Shift_R"
        }:
            return

        texto = normalizar_texto(self.var_filtro["participante"].get())
        todos = self.ROTULOS_TODOS["participante"]
        nomes = self._opcoes_participantes

        if texto:
            nomes = [n for n in nomes if texto in normalizar_texto(n)]

        self.combo_filtro["participante"]["values"] = [todos] + nomes

    def _aplicar_participante_digitado(self):
        digitado = self.var_filtro["participante"].get().strip()
        todos = self.ROTULOS_TODOS["participante"]

        if not digitado or digitado == todos:
            self.filtros.participante = None
        else:
            alvo = normalizar_texto(digitado)
            exatos = [
                n for n in self._opcoes_participantes
                if normalizar_texto(n) == alvo
            ]
            parciais = [
                n for n in self._opcoes_participantes
                if alvo in normalizar_texto(n)
            ]
            escolhido = exatos[0] if exatos else (
                parciais[0] if len(parciais) == 1 else None
            )

            if escolhido is None:
                # Não inventa um filtro por pedaço de texto.
                self.root.bell()
                self.lbl_contagem.configure(
                    text="Participante não encontrado"
                    if not parciais else "Escolha um nome da lista"
                )
                self.var_filtro["participante"].set(
                    self.filtros.participante or todos
                )
                return

            self.filtros.participante = escolhido

        self._ao_mudar_navegacao()

    def _remover_filtro(self, chave):
        f = self.filtros

        if chave == "genero":
            f.genero = None
        elif chave == "participante":
            f.participante = None
        elif chave == "classificacao":
            f.classificacao = None
        elif chave == "acesso":
            f.acesso = ACESSO_TODOS
        elif chave == "favoritos":
            f.so_favoritos = False
        elif chave == "colecao":
            f.colecao_id = None

        self._ao_mudar_navegacao()

    def _remover_busca(self):
        self._fechar_sugestoes()
        cancelar_job(self.root, self._job_busca)
        self._job_busca = None
        self.var_busca.set("")
        self._renovar_semente()
        self._sincronizar_controles()
        self.recarregar(fade=False, preservar_scroll=False)

    def limpar_filtros(self):
        """Zera todos os filtros (a busca e a ordenação continuam)."""
        self.filtros.limpar()
        self._ao_mudar_navegacao()

    def alternar_filtro_favoritos(self):
        self.filtros.so_favoritos = not self.filtros.so_favoritos
        self._ao_mudar_navegacao(fade=True)

    def abrir_colecao(self, colecao_id):
        self.filtros.colecao_id = colecao_id
        self._ao_mudar_navegacao(fade=True)

    def definir_modo_visual(self, modo):
        if modo == self.modo_visual:
            return

        self.modo_visual = modo

        try:
            self.db.definir_preferencia(PREFERENCIA_MODO, modo)
        except sqlite3.Error:
            pass   # a troca vale na sessão mesmo sem conseguir salvar

        self._sincronizar_controles()

        if self._tipo_tela in ("lista", "termo"):
            self._recarregar_tela_atual(fade=False, preservar_scroll=True)

    def _aplicar_navegacao(self, itens):
        """Filtros cumulativos + ordenação sobre os itens recebidos."""
        return aplicar_navegacao(
            itens, self.db.metadados_navegacao(), self.filtros,
            self.ordem, self._semente
        )

    def _titulo_contexto(self):
        partes = []

        if self.filtros.so_favoritos:
            partes.append("♥ Favoritos")

        if self.filtros.colecao_id is not None:
            colecao = self.db.obter_colecao(self.filtros.colecao_id)

            if colecao:
                partes.append(f"📁 {colecao[1]}")

        return "  ·  ".join(partes)

    def _atualizar_resumo(self, quantidade):
        total = len(self.db.todos())
        filtrando = (
            self.filtros.algum_ativo() or bool(self.var_busca.get().strip())
        )

        if filtrando:
            texto = (
                f"{self._plural(quantidade, 'resultado', 'resultados')}"
                f" de {total}"
            )
        else:
            texto = self._plural(total, "item", "itens")

        self.lbl_contagem.configure(text=texto)

    def _mostrar_estado_vazio(self):
        busca = bool(self.var_busca.get().strip())
        filtrando = self.filtros.algum_ativo()

        if not (busca or filtrando):
            tk.Label(
                self.frame_scroll,
                text="Nenhum item encontrado. "
                     "Clique em '＋ Adicionar' para começar.",
                bg=FUNDO, fg="gray", font=("Segoe UI", 11)
            ).pack(pady=30)
            return

        caixa = tk.Frame(self.frame_scroll, bg=FUNDO)
        caixa.pack(pady=30)

        tk.Label(
            caixa,
            text="Nenhum item corresponde à busca e aos filtros atuais.",
            bg=FUNDO, fg="gray", font=("Segoe UI", 11)
        ).pack()

        acoes = tk.Frame(caixa, bg=FUNDO)
        acoes.pack(pady=(12, 0))

        if filtrando:
            tk.Button(
                acoes, text="✕ Limpar filtros", command=self.limpar_filtros,
                bg=COR_DESTAQUE, fg="white", bd=0, padx=12, pady=5,
                font=("Segoe UI", 9, "bold"), cursor="hand2",
                activebackground="#b00710", activeforeground="white"
            ).pack(side="left", padx=4)

        if busca:
            tk.Button(
                acoes, text="Limpar busca", command=self._remover_busca,
                bg="#333", fg="white", bd=0, padx=12, pady=5,
                font=("Segoe UI", 9, "bold"), cursor="hand2",
                activebackground="#444", activeforeground="white"
            ).pack(side="left", padx=4)

    # ----- favoritos e coleções (ações) -----

    def alternar_favorito(self, item):
        try:
            favorito = self.db.alternar_favorito(item[0])
        except sqlite3.Error as erro:
            messagebox.showerror("Erro", str(erro))
            return

        if favorito:
            self._favoritos.add(item[0])
        else:
            self._favoritos.discard(item[0])

        notificar(
            "Favorito adicionado." if favorito else "Favorito removido.",
            "ok", chave="favorito")
        self._atualizar_marcas_favorito()

        # Atualização localizada; só refaz a lista se o item deveria sumir.
        if (
            self.filtros.so_favoritos
            and not favorito
            and self._tipo_tela in ("lista", "termo")
        ):
            self._recarregar_tela_atual(fade=False, preservar_scroll=True)

    def _atualizar_marcas_favorito(self):
        for atualizar in list(self._atualizadores_favorito):
            try:
                atualizar(self._favoritos)
            except tk.TclError:
                pass

    def abrir_dialogo_colecoes_item(self, item):
        self._fechar_sugestoes()
        JanelaColecoesItem(
            self.root, self.db, item, self._apos_alterar_colecoes
        )

    def abrir_gerenciador_colecoes(self):
        self._fechar_sugestoes()
        JanelaGerenciarColecoes(
            self.root, self.db, self._apos_alterar_colecoes,
            self.abrir_colecao
        )

    def _apos_alterar_colecoes(self, salvou_itens=True):
        # A lista só precisa ser refeita se uma coleção a influencia (filtro
        # ativo, possivelmente apagado agora) ou se estamos nos detalhes,
        # que exibem as coleções do item.
        afeta_tela = (
            self.filtros.colecao_id is not None
            or self._tipo_tela == "detalhes"
        )

        self._atualizar_opcoes_filtros()
        self._sincronizar_controles()

        if salvou_itens and afeta_tela:
            self._redesenhar_tela_atual()

    def _nova_colecao_rapida(self):
        nome = simpledialog.askstring(
            "Nova coleção", "Nome da coleção:", parent=self.root
        )

        if nome is None:
            return

        try:
            self.db.criar_colecao(nome)
        except ValueError as erro:
            messagebox.showwarning("Coleção", str(erro))
            return

        self._apos_alterar_colecoes(salvou_itens=False)

    def _novo_menu(self):
        return tk.Menu(
            self.root, tearoff=0, bg="#1c1c1c", fg="white",
            activebackground=COR_DESTAQUE, activeforeground="white",
            bd=0, font=("Segoe UI", 10)
        )

    def _mostrar_menu_colecoes(self):
        self._fechar_sugestoes()
        menu = self._novo_menu()
        colecoes = self.db.colecoes()

        for colecao_id, nome, quantidade in colecoes:
            marca = "● " if self.filtros.colecao_id == colecao_id else "    "
            menu.add_command(
                label=f"{marca}📁 {nome}  ({quantidade})",
                command=lambda c=colecao_id: self.abrir_colecao(c)
            )

        if colecoes:
            menu.add_separator()

        if self.filtros.colecao_id is not None:
            menu.add_command(
                label="Ver todos os itens (sair da coleção)",
                command=lambda: self._remover_filtro("colecao")
            )

        menu.add_command(
            label="＋ Nova coleção…", command=self._nova_colecao_rapida
        )
        menu.add_command(
            label="⚙ Gerenciar coleções…",
            command=self.abrir_gerenciador_colecoes
        )

        botao = self.btn_nav_colecoes

        try:
            menu.tk_popup(
                botao.winfo_rootx(),
                botao.winfo_rooty() + botao.winfo_height()
            )
        finally:
            menu.grab_release()

    def mostrar_menu_item(self, event, item):
        self._fechar_sugestoes()
        menu = self._novo_menu()
        favorito = item[0] in self._favoritos

        menu.add_command(
            label="Abrir detalhes", command=lambda: self.ver_detalhes(item)
        )
        menu.add_command(
            label=(
                "♡ Remover dos favoritos" if favorito
                else "♥ Adicionar aos favoritos"
            ),
            command=lambda: self.alternar_favorito(item)
        )
        menu.add_command(
            label="📁 Coleções…",
            command=lambda: self.abrir_dialogo_colecoes_item(item)
        )

        colecao_id = self.filtros.colecao_id
        colecao = (
            self.db.obter_colecao(colecao_id)
            if colecao_id is not None else None
        )

        if colecao:
            menu.add_command(
                label=f"Remover da coleção “{colecao[1]}”",
                command=lambda: self.remover_da_colecao(colecao_id, item)
            )

        menu.add_separator()
        menu.add_command(
            label="✏️ Editar", command=lambda: self.editar_item(item)
        )
        menu.add_command(
            label="🧭 Editar com o assistente",
            command=lambda: self.abrir_assistente(item)
        )
        menu.add_command(
            label="🗑️ Excluir", command=lambda: self.deletar_item(item)
        )

        try:
            menu.tk_popup(event.x_root, event.y_root)
        finally:
            menu.grab_release()

    def remover_da_colecao(self, colecao_id, item):
        """Tira o item da coleção; o item continua no catálogo."""
        self.db.remover_item_colecao(colecao_id, item[0])
        self._apos_alterar_colecoes()

    def _montar_filtros_classificacao(self):
        self.frame_filtros = tk.Frame(self.root, bg=FUNDO)
        self.frame_filtros.pack(fill="x", padx=15, pady=(0, 8))
        self._atualizar_filtros_classificacao()

    def _atualizar_filtros_classificacao(self):
        for widget in self.frame_filtros.winfo_children():
            widget.destroy()

        classificacoes = self.db.classificacoes_existentes()

        if self.filtro_classificacao_ativo is not None:
            alvo = self._normalizar_para_comparacao(
                self.filtro_classificacao_ativo
            )
            existentes = {
                self._normalizar_para_comparacao(c)
                for c in classificacoes
            }

            if alvo not in existentes:
                self.filtro_classificacao_ativo = None

        for classificacao in classificacoes:
            ativo = (
                self.filtro_classificacao_ativo is not None
                and self._normalizar_para_comparacao(
                    self.filtro_classificacao_ativo
                ) == self._normalizar_para_comparacao(classificacao)
            )

            tk.Button(
                self.frame_filtros,
                text=classificacao,
                bg="#e50914" if ativo else "#262626",
                fg="white",
                bd=0,
                font=("Segoe UI", 9, "bold"),
                activebackground="#b00710" if ativo else "#3a3a3a",
                padx=10, pady=5, cursor="hand2",
                command=lambda c=classificacao:
                    self._alternar_filtro_classificacao(c)
            ).pack(side="left", padx=4)

    def _alternar_filtro_classificacao(self, classificacao):
        mesmo = (
            self.filtro_classificacao_ativo is not None
            and self._normalizar_para_comparacao(
                self.filtro_classificacao_ativo
            ) == self._normalizar_para_comparacao(classificacao)
        )

        self.filtro_classificacao_ativo = None if mesmo else classificacao
        self._ao_mudar_navegacao(fade=True)

    def _ao_digitar_busca(self, event=None):
        if event and event.keysym in {
            "Escape", "Shift_L", "Shift_R",
            "Control_L", "Control_R", "Alt_L", "Alt_R",
            "Left", "Right", "Up", "Down"
        }:
            return

        # Refazer a grade inteira a cada tecla era o maior custo ao
        # digitar: agora espera o usuário parar um instante.
        cancelar_job(self.root, self._job_busca)
        self._job_busca = self.root.after(
            ATRASO_BUSCA_MS, self._executar_busca
        )

        termo = self.var_busca.get().strip()

        if not termo:
            self._fechar_sugestoes()
            return

        sugestoes = self.db.sugestoes(termo, limite=5)

        if sugestoes:
            self._mostrar_sugestoes(sugestoes)
        else:
            self._fechar_sugestoes()

    def _executar_busca(self):
        self._job_busca = None
        self._renovar_semente()
        self._sincronizar_controles()
        self.pesquisar()

        if self.entry_busca.get().strip():
            notificar("Pesquisa concluída.", "info", chave="pesquisa")

    def _fechar_sugestoes(self):
        if self.popup_sugestoes is not None:
            try:
                self.popup_sugestoes.destroy()
            except tk.TclError:
                pass

            self.popup_sugestoes = None

    def _mostrar_sugestoes(self, sugestoes):
        self._fechar_sugestoes()

        popup = tk.Toplevel(self.root)
        popup.wm_overrideredirect(True)
        popup.configure(bg="#1a1a1a")
        self.popup_sugestoes = popup

        x = self.entry_busca.winfo_rootx()
        y = (
            self.entry_busca.winfo_rooty()
            + self.entry_busca.winfo_height()
        )
        largura = self.entry_busca.winfo_width()
        popup.geometry(f"{largura}x{len(sugestoes) * px(34)}+{x}+{y}")

        for tipo, valor in sugestoes:
            if tipo == "item":
                texto = f"🎬 {valor[1]}"
                comando = lambda i=valor: self._selecionar_sugestao_item(i)
            else:
                texto = f"🎭 {valor}"
                comando = lambda g=valor: self._selecionar_sugestao_genero(g)

            label = tk.Label(
                popup, text=texto, bg="#1a1a1a", fg="white",
                anchor="w", font=("Segoe UI", 10),
                padx=10, pady=6, cursor="hand2"
            )
            label.pack(fill="x")
            label.bind("<Button-1>", lambda e, c=comando: c())
            label.bind(
                "<Enter>", lambda e, w=label: w.configure(bg="#333333")
            )
            label.bind(
                "<Leave>", lambda e, w=label: w.configure(bg="#1a1a1a")
            )

        popup.lift()

    def _selecionar_sugestao_item(self, item):
        self._fechar_sugestoes()
        self.var_busca.set(item[1])
        self._sincronizar_controles()
        self.ver_detalhes(item)

    def _selecionar_sugestao_genero(self, genero):
        self._fechar_sugestoes()
        self.var_busca.set(genero)
        self._renovar_semente()
        self._sincronizar_controles()
        self.carregar_grid(self.db.buscar_por_genero(genero), fade=True)

    def _montar_area_scroll(self):
        container = tk.Frame(self.root, bg=FUNDO)
        container.pack(fill="both", expand=True)

        estado = {"job": None}

        def parar(event=None):
            cancelar_job(self.root, estado["job"])
            estado["job"] = None

        def repetir(delta, primeiro=False):
            animar_scroll_pixels(self.canvas, delta)
            atraso = 260 if primeiro else 220
            estado["job"] = self.root.after(
                atraso, lambda: repetir(delta)
            )

        def iniciar(delta):
            parar()
            repetir(delta, primeiro=True)

        cima = tk.Button(
            container, text="▲", bg="#1a1a1a", fg="white",
            activebackground="#333", bd=0,
            font=("Segoe UI", 12, "bold"), height=1
        )
        cima.pack(side="top", fill="x", padx=40, pady=(2, 0))

        baixo = tk.Button(
            container, text="▼", bg="#1a1a1a", fg="white",
            activebackground="#333", bd=0,
            font=("Segoe UI", 12, "bold"), height=1
        )
        baixo.pack(side="bottom", fill="x", padx=40, pady=(0, 2))

        for botao, delta in ((cima, -220), (baixo, 220)):
            botao.bind(
                "<ButtonPress-1>", lambda e, d=delta: iniciar(d)
            )
            botao.bind("<ButtonRelease-1>", parar)
            botao.bind("<Leave>", parar)

        self.canvas = tk.Canvas(
            container, bg=FUNDO, highlightthickness=0
        )
        self.canvas._rolagem_vertical = True
        self.canvas.pack(side="top", fill="both", expand=True)

        self.frame_scroll = tk.Frame(self.canvas, bg=FUNDO)
        self.canvas_window = self.canvas.create_window(
            (0, 0), window=self.frame_scroll, anchor="nw"
        )

        vincular_layout_scroll(
            self.canvas, self.frame_scroll, self.canvas_window
        )

        def destruir(event):
            if event.widget is container:
                parar()
                cancelar_job(
                    self.canvas,
                    getattr(self.canvas, "_job_scroll_vertical", None)
                )

        container.bind("<Destroy>", destruir, add="+")

    def _com_fade(self, acao, fade):
        """Executa a troca de tela, com fade out/in quando `fade` é True."""
        # A última navegação pedida vence: uma troca ainda pendente no
        # fade (já superada) não pode sobrescrever a tela mais nova.
        self._token_tela += 1
        token = self._token_tela

        if not fade:
            acao()
            return

        def executar():
            if token == self._token_tela:
                self._entrada_animada = True
                try:
                    acao()
                finally:
                    self._entrada_animada = False

        # Uma busca agendada pelo teclado não pode sobrescrever a tela
        # para a qual o usuário acabou de navegar.
        cancelar_job(self.root, self._job_busca)
        self._job_busca = None
        self.transicao.executar(executar)

    def _limpar_tela(self):
        # Saindo da biblioteca completa (sem busca nem filtros): guarda onde
        # o usuário estava para «Início»/«Voltar» devolvê-lo ao mesmo ponto.
        if self._home_visivel and self._tipo_tela == "lista":
            self._estado_inicio = (
                self.modo_visual, capturar_scroll(self.canvas),
                self._semente_home)

        self._home_visivel = False
        self._geracao_tela += 1
        cancelar_job(self.root, self._job_scroll_final)
        self._job_scroll_final = None

        cancelar_job(
            self.canvas,
            getattr(self.canvas, "_job_scroll_vertical", None)
        )
        self.canvas._job_scroll_vertical = None

        for widget in self.frame_scroll.winfo_children():
            widget.destroy()

        # Estado dos favoritos e atualizadores da tela que será montada.
        self._favoritos = self.db.favoritos_ids()
        self._atualizadores_favorito = []
        self._atualizadores_selecao = []
        self._ids_visiveis = []

    def _agendar_scroll(self, fracao=0.0):
        cancelar_job(self.root, self._job_scroll_final)
        geracao = self._geracao_tela

        def finalizar():
            self._job_scroll_final = None

            if geracao != self._geracao_tela:
                return

            if not widget_existe(self.canvas):
                return

            self.canvas.update_idletasks()

            if geracao == self._geracao_tela:
                restaurar_scroll(self.canvas, fracao)

        self._job_scroll_final = self.root.after_idle(finalizar)

    def _botao_voltar(self, texto="← Voltar"):
        tk.Button(
            self.frame_scroll, text=texto,
            command=self.voltar_lista_completa,
            bg=FUNDO, fg="#e50914", bd=0,
            font=("Segoe UI", 10, "bold"), cursor="hand2"
        ).pack(anchor="w", padx=15, pady=(10, 0))

    def voltar_lista_completa(self):
        """Volta à biblioteca completa: sem busca e sem nenhum filtro."""
        # Já está na biblioteca completa: nada a fazer (não reseta nada).
        if self._home_visivel and self._tipo_tela == "lista":
            return

        self._fechar_sugestoes()
        cancelar_job(self.root, self._job_busca)
        self._job_busca = None
        self.var_busca.set("")
        self.filtros.limpar()

        # Volta ao ponto onde o usuário estava: mesma ordem (semente) e
        # mesma rolagem da última vez que viu a biblioteca completa.
        estado = self._estado_inicio
        fracao = None

        if estado and estado[0] == self.modo_visual:
            self._semente = estado[2]
            fracao = estado[1]
        else:
            self._renovar_semente()

        self._atualizar_filtros_classificacao()
        self._sincronizar_controles()
        self.carregar_grid(
            self.db.todos(), fade=True, fracao_inicial=fracao
        )

    def _normalizar_para_comparacao(self, texto):
        return chave_classificacao(texto)

    def _agrupar_por_genero(self, itens, classificacoes=None):
        if classificacoes is None:
            classificacoes = self.db.classificacoes_por_id()

        grupos = {}
        ordem = []

        for item in itens:
            classificacao = classificacoes.get(item[0], "")
            chave_classificacao = self._normalizar_para_comparacao(
                classificacao
            )
            generos = partes_tags(limpar_generos(item[5])) or ["Sem Gênero"]

            for genero in generos:
                chave_genero = self._normalizar_para_comparacao(genero)
                chave = (chave_classificacao, chave_genero)

                if classificacao:
                    if chave_classificacao == chave_genero:
                        titulo = classificacao
                    else:
                        titulo = f"{classificacao}: {genero}"
                else:
                    titulo = genero

                if chave not in grupos:
                    grupos[chave] = {
                        "titulo": titulo, "itens": [], "ids": set()
                    }
                    ordem.append(chave)

                # Evita repetição se um item possuir tags equivalentes.
                if item[0] not in grupos[chave]["ids"]:
                    grupos[chave]["ids"].add(item[0])
                    grupos[chave]["itens"].append(item)

        return [
            (grupos[chave]["titulo"], grupos[chave]["itens"])
            for chave in ordem
        ]

    def _intercalar_grupos(self, grupos):
        filas = {}
        ordem = []

        for titulo, itens in grupos:
            chave = titulo.split(":", 1)[0].strip().casefold()

            if chave not in filas:
                filas[chave] = deque()
                ordem.append(chave)

            filas[chave].append((titulo, itens))

        resultado = []

        restantes = True

        while restantes:
            restantes = False

            for chave in ordem:
                if filas[chave]:
                    resultado.append(filas[chave].popleft())
                    restantes = True

        return resultado

    def _criar_linha_scroll(
        self, parent, titulo, itens, mostrar_titulo=True
    ):
        if mostrar_titulo and titulo:
            tk.Label(
                parent, text=titulo, bg=FUNDO, fg="white",
                font=("Segoe UI", 13, "bold")
            ).pack(anchor="w", padx=15, pady=(18, 8))

        carrossel = CarrosselLinha(
            parent, itens, self._clique_item, self.cache_fotos,
            viewport=self.canvas, acoes=self.acoes
        )
        carrossel.pack(fill="x", padx=15)
        self._atualizadores_favorito.append(carrossel.atualizar_favoritos)
        self._atualizadores_selecao.append(carrossel.atualizar_selecao)

    def _montar_tags_clicaveis(self, parent, rotulo_campo, texto_tags):
        linha = tk.Frame(parent, bg=FUNDO_CARD)
        linha.pack(fill="x", pady=2, anchor="w")

        tk.Label(
            linha, text=rotulo_campo,
            bg=FUNDO_CARD, fg="#aaaaaa", font=("Segoe UI", 9)
        ).pack(side="left")

        for tag in partes_tags(texto_tags):
            tk.Button(
                linha, text=tag,
                bg=FUNDO_CARD, fg="#e5a0a4", bd=0,
                font=("Segoe UI", 9, "underline"), cursor="hand2",
                activeforeground="white", activebackground=FUNDO_CARD,
                command=lambda t=tag: self.pesquisar_termo(t)
            ).pack(side="left", padx=(6, 0))

    def pesquisar_termo(self, termo):
        self._fechar_sugestoes()
        self.var_busca.set(termo)
        self._renovar_semente()
        self._sincronizar_controles()
        self.mostrar_resultados_termo(
            termo, self.db.buscar_por_termo_exato(termo)
        )

    def _renderizar_itens(self, parent, itens, classificacoes, fracao=0.0):
        """
        Camada de apresentação: recebe os itens JÁ filtrados e ordenados e
        os desenha no modo escolhido (carrosséis por gênero ou grade).
        """
        self._ids_visiveis = [i[0] for i in itens]

        if self.modo_visual == MODO_GRADE:
            grade = GradeBiblioteca(
                parent, itens, self._clique_item, self.editar_item,
                self.deletar_item, self.cache_fotos, viewport=self.canvas,
                acoes=self.acoes, favoritos=self._favoritos,
                fracao_inicial=fracao
            )
            grade.pack(fill="x", padx=15, pady=(8, 12))
            self._atualizadores_favorito.append(grade.atualizar_favoritos)
            self._atualizadores_selecao.append(grade.atualizar_selecao)
            return

        grupos = self._intercalar_grupos(
            self._agrupar_por_genero(itens, classificacoes)
        )

        if len(grupos) > LIMITE_LINHAS_VIRTUAIS:
            self._renderizar_linhas_virtuais(parent, grupos)
            return

        for nome_genero, itens_genero in grupos:
            self._criar_linha_scroll(parent, nome_genero, itens_genero)

    def _renderizar_linhas_virtuais(self, parent, grupos):
        """Muitos gêneros: só as linhas visíveis existem (ver LinhasVirtuais)."""
        def criar_linha(canvas, titulo, itens_linha):
            bloco = tk.Frame(canvas, bg=FUNDO)
            tk.Label(
                bloco, text=titulo, bg=FUNDO, fg="white",
                font=("Segoe UI", 13, "bold")
            ).pack(anchor="w", padx=15, pady=(18, 8))
            carrossel = CarrosselLinha(
                bloco, itens_linha, self._clique_item, self.cache_fotos,
                viewport=self.canvas, acoes=self.acoes
            )
            carrossel.pack(fill="x", padx=15)
            return bloco, carrossel

        linhas = LinhasVirtuais(
            parent, self.canvas, grupos, criar_linha)
        linhas.pack(fill="x")
        self._atualizadores_favorito.append(linhas.atualizar_favoritos)
        self._atualizadores_selecao.append(linhas.atualizar_selecao)

    def mostrar_resultados_termo(
        self, termo, itens, fade=True, preservar_scroll=False
    ):
        self._com_fade(
            lambda: self._montar_resultados_termo(
                termo, itens, preservar_scroll
            ),
            fade
        )

    def _montar_resultados_termo(self, termo, itens, preservar_scroll=False):
        fracao = capturar_scroll(self.canvas) if preservar_scroll else 0.0

        self._limpar_tela()
        self._tipo_tela = "termo"
        self._termo_atual = termo
        self._item_detalhes = None

        itens = self._aplicar_navegacao(itens)

        self._botao_voltar("← Voltar à lista completa")

        tk.Label(
            self.frame_scroll, text=f"Resultados para: {termo}",
            bg=FUNDO, fg="white", font=("Segoe UI", 13, "bold")
        ).pack(anchor="w", padx=15, pady=(15, 8))

        self._atualizar_resumo(len(itens))

        if itens:
            self._renderizar_itens(
                self.frame_scroll, itens, self.db.classificacoes_por_id(),
                fracao
            )
        else:
            self._mostrar_estado_vazio()

        self._agendar_scroll(fracao)

    def abrir_cadastro(self, item=None):
        self._fechar_sugestoes()

        editando = item is not None
        item_id = item[0] if item else None
        fracao_anterior = capturar_scroll(self.canvas)

        estava_nos_detalhes = (
            self._tipo_tela == "detalhes"
            and self._item_detalhes == item_id
        )

        pasta_anterior = (
            self._pasta_detalhes_idx if estava_nos_detalhes else None
        )

        def ao_salvar():
            self._apos_salvar_item(
                item_id=item_id,
                editando=editando,
                fracao_detalhes=(
                    fracao_anterior if estava_nos_detalhes else 0.0
                ),
                pasta_idx=pasta_anterior
            )

        JanelaCadastro(
            self.root, self.db, ao_salvar, item,
            abrir_existente=lambda card: self.ver_detalhes(card))

    def abrir_assistente(self, item=None):
        """Cadastro guiado em 4 passos (alternativa ao formulário)."""
        self._fechar_sugestoes()
        editando = item is not None
        item_id = item[0] if item else None

        AssistenteCadastro(
            self.root, self.db,
            lambda: self._apos_salvar_item(item_id=item_id, editando=editando),
            item, abrir_existente=lambda card: self.ver_detalhes(card))

    def _atualizar_filtros_disponiveis(self):
        """Botões de classificação e seletores após mudar o catálogo."""
        self._atualizar_filtros_classificacao()
        self._atualizar_opcoes_filtros()
        self._sincronizar_controles()

    def _apos_salvar_item(
        self, item_id=None, editando=False,
        fracao_detalhes=0.0, pasta_idx=None
    ):
        # Os filtros ativos são mantidos (só somem se o valor deixou de
        # existir); favorito e coleções ficam em tabelas próprias e não
        # são afetados pela edição.
        notificar("Item salvo com sucesso.", "ok", chave="item_salvo")
        self._atualizar_filtros_disponiveis()

        if editando and item_id is not None:
            atualizado = self.db.obter_card(item_id)

            if atualizado:
                self.ver_detalhes(
                    atualizado,
                    fracao_scroll=fracao_detalhes,
                    pasta_idx=pasta_idx,
                    fade=False
                )
                return

        self.recarregar()

    def editar_item(self, item):
        self.abrir_cadastro(item)

    def deletar_item(self, item):
        if not messagebox.askyesno(
            "Confirmar",
            f"Remover '{item[1]}' do catálogo?\n"
            "(Os arquivos originais NÃO serão apagados)"
        ):
            return

        lixeira_id = self.db.remover(item[0])
        self._selecao.discard(item[0])
        self._atualizar_filtros_disponiveis()
        self.recarregar()
        self._mostrar_aviso_desfazer(item[1], lixeira_id)

    def _mostrar_aviso_desfazer(self, nome, lixeira_id):
        """Notificação «Desfazer» por alguns segundos após remover um item."""
        self._fechar_aviso_desfazer()

        if lixeira_id is None:
            return

        toast = notificar(
            f"«{nome}» foi removido do catálogo.", "info",
            acao=("Desfazer", lambda: self.desfazer_exclusao(lixeira_id)),
            chave=f"desfazer_{lixeira_id}")

        if toast is not None:
            self._aviso_desfazer = toast["quadro"]
            self._toast_desfazer = toast

    def _fechar_aviso_desfazer(self):
        toast = getattr(self, "_toast_desfazer", None)

        if toast is not None and Notificador.atual is not None:
            Notificador.atual._remover(toast, animar=False)

        self._toast_desfazer = None
        self._aviso_desfazer = None

    def desfazer_exclusao(self, lixeira_id):
        self._fechar_aviso_desfazer()

        try:
            novo = self.db.restaurar_da_lixeira(lixeira_id)
        except (sqlite3.Error, ValueError, KeyError) as erro:
            messagebox.showerror(
                "Desfazer", f"Não foi possível restaurar o item: {erro}")
            return

        self._depois_de_restaurar(novo)
        notificar("Item restaurado no catálogo.", "ok")

    def _depois_de_restaurar(self, novo_id=None):
        self._favoritos = self.db.favoritos_ids()
        self._atualizar_filtros_disponiveis()
        self._recarregar_tela_atual(fade=False, preservar_scroll=True)

    def abrir_lixeira(self):
        JanelaLixeira(self.root, self.db, self._depois_de_restaurar)

    def abrir_backup(self):
        JanelaBackup(self.root, self.db, self._depois_de_restaurar)

    def _iniciar_backup_automatico(self):
        """Backup periódico em segundo plano, sem travar a abertura."""
        gerenciador = GerenciadorBackup(self.db)

        if not gerenciador.backup_automatico_devido() or self._backup_rodando:
            return

        self._backup_rodando = True
        fila = queue.Queue()

        def tarefa():
            fila.put(gerenciador.backup_automatico_isolado())

        def verificar():
            try:
                caminho = fila.get_nowait()
            except queue.Empty:
                self.root.after(200, verificar)
                return

            self._backup_rodando = False

            if caminho:
                try:
                    gerenciador.registrar_backup_automatico()
                except sqlite3.Error:
                    pass

        threading.Thread(target=tarefa, daemon=True).start()
        self.root.after(200, verificar)

    def recarregar(self, fade=False, preservar_scroll=True):
        termo = self.var_busca.get().strip()
        itens = self.db.buscar(termo) if termo else self.db.todos()
        self.carregar_grid(
            itens, preservar_scroll=preservar_scroll, fade=fade
        )

    def pesquisar(self):
        self.recarregar()

    def carregar_grid(
        self, itens, titulo=None, voltar=False, preservar_scroll=False,
        fade=False, fracao_inicial=None
    ):
        self._com_fade(
            lambda: self._montar_grid(
                itens, titulo, voltar, preservar_scroll, fracao_inicial
            ),
            fade
        )

    def _montar_grid(
        self, itens, titulo, voltar, preservar_scroll, fracao_inicial=None
    ):
        if preservar_scroll:
            fracao = capturar_scroll(self.canvas)
        else:
            fracao = fracao_inicial or 0.0
        classificacoes = self.db.classificacoes_por_id()

        self._limpar_tela()
        self._tipo_tela = "lista"
        self._termo_atual = None
        self._item_detalhes = None
        self._pasta_detalhes_idx = None

        # Filtros e ordenação usam os dados do item, não o texto do
        # título da linha; assim, itens sem gênero também entram.
        itens = self._aplicar_navegacao(itens)
        contexto = self._titulo_contexto()

        if voltar or (contexto and not titulo):
            self._botao_voltar("← Voltar à lista completa")

        if titulo or contexto:
            tk.Label(
                self.frame_scroll, text=titulo or contexto,
                bg=FUNDO, fg="white", font=("Segoe UI", 13, "bold")
            ).pack(anchor="w", padx=15, pady=(15, 8))

        self._atualizar_resumo(len(itens))

        if not itens:
            self._mostrar_estado_vazio()
        else:
            if (
                self.modo_visual == MODO_CARROSSEIS
                and not titulo
                and not voltar
                and not self.filtros.algum_ativo()
                and not self.var_busca.get().strip()
            ):
                continuar = self.db.itens_continuar(limite=15)

                if continuar:
                    self._criar_linha_scroll(
                        self.frame_scroll, "Continuar", continuar
                    )

            self._renderizar_itens(
                self.frame_scroll, itens, classificacoes, fracao
            )

        # Biblioteca completa (sem busca, filtros, título ou «voltar»)?
        # Marca para que «Início» possa devolver o usuário a este ponto.
        self._home_visivel = not (
            titulo or voltar or contexto
            or self.filtros.algum_ativo()
            or self.var_busca.get().strip()
        )
        if self._home_visivel:
            self._semente_home = self._semente

        # Também finaliza quando a busca não encontrou resultados.
        self._agendar_scroll(fracao)

    def ver_detalhes(
        self, item, fracao_scroll=0.0, pasta_idx=None, fade=True
    ):
        self._fechar_sugestoes()
        self._com_fade(
            lambda: self._montar_detalhes(item, fracao_scroll, pasta_idx),
            fade
        )

    def _montar_detalhes(self, item, fracao_scroll, pasta_idx):
        self._limpar_tela()

        self._tipo_tela = "detalhes"
        self._item_detalhes = item[0]
        self._pasta_detalhes_idx = None
        # Só a entrada vinda de uma transição ganha o efeito escalonado
        # (recarregar após editar/favoritar não deve "piscar" de novo).
        self._animar_entrada = getattr(self, "_entrada_animada", False)

        self._botao_voltar()

        try:
            self._renderizar_detalhes(item, pasta_idx=pasta_idx)
        except Exception:
            tk.Label(
                self.frame_scroll,
                text="⚠ Erro ao exibir detalhes:",
                bg=FUNDO, fg="red", font=("Segoe UI", 10, "bold")
            ).pack(anchor="w", padx=15, pady=(10, 0))

            caixa = tk.Text(
                self.frame_scroll, height=15, wrap="word",
                bg="#1a1a1a", fg="#ff8080"
            )
            caixa.insert("1.0", traceback.format_exc())
            caixa.pack(fill="x", padx=15, pady=10)

        self._agendar_scroll(fracao_scroll)

    def ampliar_capa(self, item):
        """Abre a capa do item em tamanho grande (uma janela por vez)."""
        atual = getattr(self, "_janela_capa", None)

        if atual is not None and widget_existe(atual):
            atual.destroy()

        caminho = item[3]

        if not caminho or diagnosticar_capa(caminho) != "ok":
            notificar("Este item não tem uma capa válida para ampliar.",
                      "info", chave="capa_ampliada")
            return

        self._janela_capa = JanelaCapaAmpliada(self.root, item[1], caminho)

    def _renderizar_detalhes(self, item, pasta_idx=None):
        item_id, nome, arquivos_texto, capa, palavras_chave, generos = item

        grupos = decodificar_grupos(arquivos_texto)
        extras = self.db.obter_extras(item_id)
        participantes = extras["participantes"]
        sinopse = extras["sinopse"]
        acessados = extras["acessados"]

        detalhe = tk.Frame(
            self.frame_scroll, bg=FUNDO_CARD, padx=20, pady=20
        )
        detalhe.pack(fill="x", padx=15, pady=15)

        topo = tk.Frame(detalhe, bg=FUNDO_CARD)
        topo.pack(fill="x")

        # Dentro do item, clicar na capa a mostra em tamanho grande.
        card = CardWidget(
            topo, item, lambda i: self.ampliar_capa(item),
            self.editar_item, self.deletar_item, self.cache_fotos
        )
        card.pack(side="left", padx=(0, 20), anchor="n")

        info = tk.Frame(topo, bg=FUNDO_CARD)
        info.pack(side="left", fill="both", expand=True)

        linha_titulo = tk.Frame(info, bg=FUNDO_CARD)
        linha_titulo.pack(fill="x", pady=(0, 8))

        tk.Label(
            linha_titulo, text=nome, bg=FUNDO_CARD, fg="white",
            font=("Segoe UI", 16, "bold"), anchor="w"
        ).pack(side="left")

        tk.Button(
            linha_titulo, text="✏️ Editar item",
            command=lambda: self.editar_item(item),
            bg="#333", fg="white", bd=0,
            font=("Segoe UI", 9), padx=10, pady=3
        ).pack(side="left", padx=10)

        tk.Button(
            linha_titulo, text="🗂 Organizar arquivos",
            command=lambda: self.organizar_arquivos(item),
            bg="#333", fg="white", bd=0, activebackground="#444",
            activeforeground="white", font=("Segoe UI", 9),
            padx=10, pady=3, cursor="hand2"
        ).pack(side="left", padx=(0, 10))

        btn_favorito = tk.Button(
            linha_titulo, command=lambda: self.alternar_favorito(item),
            bd=0, font=("Segoe UI", 9, "bold"), padx=10, pady=3,
            cursor="hand2"
        )
        btn_favorito.pack(side="left", padx=(0, 6))

        def atualizar_botao_favorito(favoritos):
            favorito = item_id in favoritos
            btn_favorito.configure(
                text="♥ Favorito" if favorito else "♡ Favoritar",
                bg="#3a1215" if favorito else "#333",
                fg=COR_FAVORITO if favorito else "white",
                activebackground="#5a1a1f" if favorito else "#444",
                activeforeground="white"
            )

        atualizar_botao_favorito(self._favoritos)
        self._atualizadores_favorito.append(atualizar_botao_favorito)

        tk.Button(
            linha_titulo, text="📁 Coleções",
            command=lambda: self.abrir_dialogo_colecoes_item(item),
            bg="#333", fg="white", bd=0, activebackground="#444",
            activeforeground="white", font=("Segoe UI", 9),
            padx=10, pady=3, cursor="hand2"
        ).pack(side="left")

        for rotulo, texto in (
            ("🧩 O que é?:", extras["tipo"]),
            ("🏷️ Palavras-chave:", palavras_chave),
            ("🎭 Gêneros:", generos),
            ("🎬 Diretor:", extras["diretor"]),
            ("🏢 Estúdio:", extras["estudio"]),
            ("🧑‍🤝‍🧑 Participantes:", participantes)
        ):
            if texto:
                self._montar_tags_clicaveis(info, rotulo, texto)

        colecoes_item = self.db.colecoes_do_item(item_id)

        if colecoes_item:
            linha_colecoes = tk.Frame(info, bg=FUNDO_CARD)
            linha_colecoes.pack(fill="x", pady=2, anchor="w")

            tk.Label(
                linha_colecoes, text="📁 Coleções:",
                bg=FUNDO_CARD, fg="#aaaaaa", font=("Segoe UI", 9)
            ).pack(side="left")

            for colecao_id, nome_colecao in colecoes_item:
                tk.Button(
                    linha_colecoes, text=nome_colecao,
                    bg=FUNDO_CARD, fg="#e5a0a4", bd=0,
                    font=("Segoe UI", 9, "underline"), cursor="hand2",
                    activeforeground="white", activebackground=FUNDO_CARD,
                    command=lambda c=colecao_id: self.abrir_colecao(c)
                ).pack(side="left", padx=(6, 0))

        if sinopse:
            tk.Label(
                info, text="📝 Sinopse:", bg=FUNDO_CARD, fg="white",
                font=("Segoe UI", 10, "bold"), anchor="w"
            ).pack(fill="x", pady=(10, 2))

            label_sinopse = tk.Label(
                info, text=sinopse, bg=FUNDO_CARD, fg="#cccccc",
                font=("Segoe UI", 9), anchor="w",
                justify="left", wraplength=px(600)
            )
            label_sinopse.pack(fill="x", pady=(0, 6))

            def ajustar_sinopse(event):
                if widget_existe(label_sinopse):
                    label_sinopse.configure(
                        wraplength=max(event.width - 10, 100)
                    )

            info.bind("<Configure>", ajustar_sinopse, add="+")

        total = sum(len(arquivos) for _, arquivos in grupos)
        tem_pastas = any(nome_grupo is not None for nome_grupo, _ in grupos)

        # ----- acompanhamento: retomada, progresso, estado, drop -----
        acomp = self.db.obter_acompanhamento(item_id)
        assistidos = acomp["assistidos"]
        est = {"ordem": self.db.obter_preferencia(
            "proximo_ordem", ORDEM_PROXIMO_CONFIGURADA)}
        botoes_arquivo = {}
        painel = tk.Frame(info, bg=FUNDO_CARD)
        painel.pack(fill="x", pady=(12, 0))
        item_atual = {"item": item}

        def sequencia():
            return sequencia_arquivos(grupos, est["ordem"])

        def entrada_de(caminho):
            return next((e for e in sequencia() if e[3] == caminho), None)

        def alvo_continuar():
            """(entrada, tem_registro). Sem registro do último arquivo
            (histórico antigo): o primeiro ainda não aberto/assistido."""
            seq = sequencia()
            atual = entrada_de(acomp["ultimo_caminho"])

            if atual:
                return atual, True

            feitos = acessados | assistidos
            pendente = next((e for e in seq if e[3] not in feitos), None)
            return (pendente or (seq[0] if seq else None)), False

        def estilizar_botao(caminho):
            entrada = botoes_arquivo.get(caminho)

            if not entrada or not widget_existe(entrada[0]):
                return

            botao, rotulo, em_grade = entrada
            assistido = caminho in assistidos
            acessado = caminho in acessados
            marca = "✔" if assistido else ("✓" if acessado else "▶")
            cor, ativo = (
                (COR_BOTAO_ASSISTIDO, COR_BOTAO_ASSISTIDO_ATIVO)
                if assistido else
                (COR_BOTAO_ACESSADO, COR_BOTAO_ACESSADO_ATIVO)
                if acessado else
                (COR_BOTAO_NORMAL, COR_BOTAO_NORMAL_ATIVO))
            contorno = (COR_ULTIMO_ARQUIVO
                        if caminho == acomp["ultimo_caminho"] else FUNDO_CARD)
            botao.configure(
                text=f"{marca} {rotulo}" if em_grade
                else f"{marca} Abrir: {rotulo}",
                bg=cor, activebackground=ativo,
                highlightbackground=contorno, highlightcolor=contorno)

        def estilizar_todos():
            for c in list(botoes_arquivo):
                estilizar_botao(c)

            atualizar_cores_pastas()

        def recarregar_acomp():
            """Relê do banco (após redefinir) mantendo os mesmos objetos."""
            novo = self.db.obter_acompanhamento(item_id)
            acessados.clear()
            acessados.update(self.db.obter_acessados(item_id))
            assistidos.clear()
            assistidos.update(novo["assistidos"])
            novo["assistidos"] = assistidos
            acomp.clear()
            acomp.update(novo)

        def atualizar_painel():
            if not widget_existe(painel):
                return

            for w in painel.winfo_children():
                w.destroy()

            prog = calcular_progresso(grupos, acessados, assistidos)
            status, automatico = status_efetivo(acomp["status"], prog)
            seq = sequencia()
            alvo, tem_registro = alvo_continuar()
            fonte = ("Segoe UI", 9)
            botao_estilo = dict(
                bg="#333", fg="white", bd=0, activebackground="#444",
                activeforeground="white", font=fonte, padx=10, pady=3,
                cursor="hand2")

            # --- último arquivo + Continuar / Próximo
            linha = tk.Frame(painel, bg=FUNDO_CARD)
            linha.pack(fill="x", pady=(0, 6))

            if tem_registro and alvo:
                quando = formatar_data_acesso(acomp["ultimo_em"])
                onde = f" — {alvo[1]}" if alvo[1] else ""
                texto = (f"⏱ Último acessado: {alvo[2]}{onde}"
                         + (f"  ·  {quando}" if quando else ""))
            elif acessados:
                texto = (f"⏱ {len(acessados)} arquivo(s) já abertos "
                         "(histórico antigo, sem registro de qual foi o "
                         "último).")
            else:
                texto = "⏱ Nenhum arquivo aberto ainda."

            tk.Label(
                linha, text=texto, bg=FUNDO_CARD, fg="#dddddd", font=fonte,
                anchor="w", justify="left", wraplength=px(560)
            ).pack(side="top", anchor="w", pady=(0, 4))

            botoes = tk.Frame(linha, bg=FUNDO_CARD)
            botoes.pack(side="top", anchor="w")
            self.btn_continuar_item = tk.Button(
                botoes, text="▶ Continuar", command=continuar,
                **{**botao_estilo, "bg": COR_BOTAO_NORMAL,
                   "activebackground": COR_BOTAO_NORMAL_ATIVO,
                   "font": ("Segoe UI", 9, "bold")})
            self.btn_continuar_item.pack(side="left", padx=(0, 8))
            self.btn_proximo_item = tk.Button(
                botoes, text="⏭ Próximo arquivo", command=proximo,
                **botao_estilo)
            self.btn_proximo_item.pack(side="left", padx=(0, 8))
            self.btn_ordem_item = tk.Button(
                botoes,
                text=("Ordem: configurada"
                      if est["ordem"] == ORDEM_PROXIMO_CONFIGURADA
                      else "Ordem: natural"),
                command=alternar_ordem, **botao_estilo)
            self.btn_ordem_item.pack(side="left")

            if not seq:
                for b in (self.btn_continuar_item, self.btn_proximo_item):
                    b.configure(state="disabled")

            # --- progresso (abertos ≠ assistidos)
            linha_prog = tk.Frame(painel, bg=FUNDO_CARD)
            linha_prog.pack(fill="x", pady=(0, 6))
            barra = tk.Canvas(
                linha_prog, width=px(220), height=px(10), bg="#333",
                highlightthickness=0)
            barra.pack(side="left")
            barra.create_rectangle(
                0, 0, 220 * prog["pct"] / 100, 10,
                fill=COR_DESTAQUE, width=0)
            self.barra_progresso_item = barra
            self.lbl_progresso_item = tk.Label(
                linha_prog, bg=FUNDO_CARD, fg="#cccccc", font=fonte,
                text=(f"{prog['pct']:.0f}%  ·  {prog['feitos']} de "
                      f"{prog['total']}  (abertos: {prog['abertos']}, "
                      f"marcados como assistidos: {prog['marcados']})"))
            self.lbl_progresso_item.pack(side="left", padx=10)

            # --- estado manual
            linha_status = tk.Frame(painel, bg=FUNDO_CARD)
            linha_status.pack(fill="x", pady=(0, 6))
            tk.Label(
                linha_status, text="Estado:", bg=FUNDO_CARD, fg="#aaaaaa",
                font=fonte).pack(side="left", padx=(0, 6))
            self.botoes_status_item = {}

            for chave, nome_status in STATUS_ROTULOS:
                ativo = (not automatico) and status == chave
                b = tk.Button(
                    linha_status, text=nome_status,
                    command=lambda c=chave: definir_estado(c),
                    **{**botao_estilo,
                       "bg": COR_DESTAQUE if ativo else "#333"})
                b.pack(side="left", padx=(0, 4))
                self.botoes_status_item[chave] = b

            b = tk.Button(
                linha_status, text="Automático",
                command=lambda: definir_estado(None),
                **{**botao_estilo,
                   "bg": COR_DESTAQUE if automatico else "#333"})
            b.pack(side="left", padx=(0, 8))
            self.botoes_status_item[None] = b
            self.lbl_status_item = tk.Label(
                linha_status, bg=FUNDO_CARD, fg="#aaaaaa", font=fonte,
                text=(f"{rotulo_status(status)}"
                      + (" (automático — só você marca «Concluído»)"
                         if automatico else "")))
            self.lbl_status_item.pack(side="left")

            # --- drop e redefinir
            linha_acoes = tk.Frame(painel, bg=FUNDO_CARD)
            linha_acoes.pack(fill="x")
            self.btn_drop_item = tk.Button(
                linha_acoes,
                text=("↩ Retomar (voltar a «Continuar»)" if acomp["dropado"]
                      else "⏏ Drop (tirar de «Continuar»)"),
                command=alternar_drop,
                **{**botao_estilo,
                   "bg": "#5a3a00" if acomp["dropado"] else "#333"})
            self.btn_drop_item.pack(side="left", padx=(0, 8))
            self.btn_redefinir_item = tk.Button(
                linha_acoes, text="🔄 Redefinir progresso do item",
                command=redefinir_item, **botao_estilo)
            self.btn_redefinir_item.pack(side="left")

            if acomp["dropado"]:
                tk.Label(
                    linha_acoes,
                    text="  Em drop: não aparece em «Continuar»; os "
                         "episódios abertos continuam marcados.",
                    bg=FUNDO_CARD, fg="#d9a441", font=("Segoe UI", 8)
                ).pack(side="left")

            self.canvas.after_idle(lambda: atualizar_scrollregion(self.canvas))

        def registrar_abertura(caminho, idx):
            agora = datetime.now().isoformat()
            anterior = acomp["ultimo_caminho"]
            acessados.add(caminho)
            self.db.marcar_acessado(item_id, caminho, agora)
            dados = acomp["arquivos"].setdefault(caminho, {
                "primeiro": agora, "ultimo": agora, "vezes": 0,
                "assistido_em": None})
            dados["ultimo"] = agora
            dados["primeiro"] = dados["primeiro"] or agora
            dados["vezes"] += 1
            acomp["ultimo_caminho"] = caminho
            acomp["ultimo_em"] = agora
            estilizar_botao(caminho)

            if anterior:
                estilizar_botao(anterior)

            atualizar_cores_pastas()
            atualizar_painel()

        def abrir_entrada(entrada):
            idx, _, rotulo, caminho = entrada

            if not abrir_caminho(caminho):
                return False

            registrar_abertura(caminho, idx)

            # Mostra a pasta do arquivo aberto, para o usuário se situar.
            if tem_pastas and self._pasta_detalhes_idx != idx:
                mostrar_arquivos_de(
                    grupos[idx][1], grupos[idx][0] or MARCA_ROTULO_OUTROS,
                    idx)

            return True

        def continuar():
            alvo, _ = alvo_continuar()

            if alvo and abrir_entrada(alvo):
                notificar(f"Continuando: {alvo[2]}", "ok",
                          chave="arquivo_aberto")

        def proximo():
            seq = sequencia()

            if not seq:
                return

            if entrada_de(acomp["ultimo_caminho"]):
                alvo = proximo_na_sequencia(seq, acomp["ultimo_caminho"])

                if alvo is None:
                    notificar("Este já é o último arquivo.", "info",
                              chave="arquivo_aberto")
                    return
            else:
                alvo, _ = alvo_continuar()

            if alvo and abrir_entrada(alvo):
                notificar(f"Próximo: {alvo[2]}", "ok", chave="arquivo_aberto")

        def alternar_ordem():
            est["ordem"] = (
                ORDEM_PROXIMO_NATURAL
                if est["ordem"] == ORDEM_PROXIMO_CONFIGURADA
                else ORDEM_PROXIMO_CONFIGURADA)
            self.db.definir_preferencia("proximo_ordem", est["ordem"])
            atualizar_painel()

        def definir_estado(status):
            self.db.definir_status(item_id, status)
            acomp["status"] = status
            atualizar_painel()

        def alternar_drop():
            novo = not acomp["dropado"]
            self.db.definir_drop(item_id, novo)
            acomp["dropado"] = novo
            atualizar_painel()
            notificar(
                "Item em drop: saiu de «Continuar»." if novo
                else "Item retomado: pode voltar a «Continuar».",
                "ok", chave="drop")

        def redefinir_item():
            if not messagebox.askyesno(
                "Redefinir progresso",
                f"Apagar todo o progresso de «{nome}»?\n\n"
                "Isso limpa arquivos abertos, marcas de assistido, datas, "
                "estado e drop. Nenhum arquivo do disco é alterado.",
                parent=self.root
            ):
                return

            self.db.resetar_progresso(item_id)
            recarregar_acomp()
            estilizar_todos()
            atualizar_painel()
            notificar("Progresso redefinido.", "ok", chave="drop")

        def alternar_assistido(caminho):
            marcar = caminho not in assistidos
            self.db.marcar_assistido(item_id, caminho, marcar)
            (assistidos.add if marcar else assistidos.discard)(caminho)
            estilizar_botao(caminho)
            atualizar_cores_pastas()
            atualizar_painel()

        def marcar_ate(caminho, lista):
            caminhos = [c for _, c in lista]

            if caminho not in caminhos:
                return

            for c in caminhos[:caminhos.index(caminho) + 1]:
                if c not in assistidos:
                    self.db.marcar_assistido(item_id, c, True)
                    assistidos.add(c)

            estilizar_todos()
            atualizar_painel()

        def menu_arquivo(evento, caminho, lista):
            dados = acomp["arquivos"].get(caminho, {})
            menu = tk.Menu(self.root, tearoff=0)
            ultimo = formatar_data_acesso(dados.get("ultimo"))
            menu.add_command(
                label=(f"Último acesso: {ultimo} ({dados.get('vezes', 0)}x)"
                       if ultimo else
                       ("Aberto (sem data: histórico antigo)"
                        if caminho in acessados else "Nunca aberto")),
                state="disabled")
            menu.add_separator()
            menu.add_command(
                label=("Desmarcar como assistido" if caminho in assistidos
                       else "Marcar como assistido"),
                command=lambda: alternar_assistido(caminho))
            menu.add_command(
                label="Marcar este e os anteriores como assistidos",
                command=lambda: marcar_ate(caminho, lista))

            try:
                menu.tk_popup(evento.x_root, evento.y_root)
            finally:
                menu.grab_release()

        atualizar_painel()

        tk.Label(
            info, text=f"📂 {total} arquivo(s) cadastrado(s):",
            bg=FUNDO_CARD, fg="white",
            font=("Segoe UI", 10, "bold"), anchor="w"
        ).pack(fill="x", pady=(12, 6))

        frame_pastas = tk.Frame(info, bg=FUNDO_CARD)

        if tem_pastas:
            frame_pastas.pack(fill="x", pady=(0, 10))

        area_arquivos = tk.Frame(info, bg=FUNDO_CARD)
        area_arquivos.pack(fill="x")

        botoes_pasta = {}
        geracao_local = self._geracao_tela

        def atualizar_cor_pasta(idx):
            entrada = botoes_pasta.get(idx)

            if entrada is None:
                return

            botao, caminhos = entrada
            completa = bool(caminhos) and all(
                c in acessados or c in assistidos for c in caminhos)

            if widget_existe(botao):
                botao.configure(
                    bg=COR_PASTA_COMPLETA if completa else COR_PASTA_NORMAL
                )

        def atualizar_cores_pastas():
            for i in list(botoes_pasta):
                atualizar_cor_pasta(i)

        def abrir_e_marcar(caminho, botao, rotulo, idx):
            if not abrir_caminho(caminho):
                return

            registrar_abertura(caminho, idx)
            notificar("Arquivo aberto.", "ok", chave="arquivo_aberto")

        animador_pasta = Animador(area_arquivos)
        DURACAO_PASTA_MS = 240

        def altura_natural():
            """Altura que o conteúdo de area_arquivos ocupa sem recorte."""
            total = 0

            for w in area_arquivos.winfo_children():
                if w.winfo_manager() != "pack":
                    continue

                pady = w.pack_info().get("pady", 0)
                valores = [int(x) for x in (
                    pady if isinstance(pady, (tuple, list)) else [pady])]
                total += w.winfo_reqheight() + (
                    sum(valores) if len(valores) == 2 else 2 * valores[0])

            return total

        def animar_altura(de, para, ao_terminar=None):
            """
            Abre/fecha a área de arquivos deslizando (altura de `de` até
            `para`). A posição da rolagem em pixels é mantida a cada quadro:
            o conteúdo acima da pasta não se mexe, então a página não pisca
            nem salta.
            """
            if (
                not CONFIG_ANIM.ativo("anim_expansao")
                or abs(para - de) < 4
            ):
                area_arquivos.pack_propagate(True)

                if ao_terminar:
                    ao_terminar()

                return

            topo_px = self.canvas.canvasy(0)
            area_arquivos.pack_propagate(False)

            def ajustar_rolagem():
                self.canvas.update_idletasks()
                bbox = atualizar_scrollregion(self.canvas)

                if bbox and bbox[3] - bbox[1] > 0:
                    total = bbox[3] - bbox[1]
                    maximo = max(total - self.canvas.winfo_height(), 0)
                    self.canvas.yview_moveto(
                        min(topo_px, maximo) / total)

            def quadro(t):
                if geracao_local != self._geracao_tela:
                    return

                area_arquivos.configure(height=max(1, int(de + (para - de) * t)))
                ajustar_rolagem()

            def fim():
                if geracao_local != self._geracao_tela:
                    return

                area_arquivos.pack_propagate(True)
                ajustar_rolagem()

                if ao_terminar:
                    ao_terminar()

            animador_pasta.rodar(
                DURACAO_PASTA_MS, quadro, fim=fim, chave="anim_expansao")

        def mostrar_arquivos_de(
            lista_arquivos,
            cabecalho=None,
            idx=None,
            animar=True,
            preservar_scroll=True
        ):
            fracao = (
                capturar_scroll(self.canvas) if preservar_scroll else None
            )
            # Ponto de partida do deslize: a altura que a área tinha (a
            # dica, ou os arquivos da pasta anterior).
            altura_inicial = area_arquivos.winfo_height()
            animador_pasta.cancelar()
            area_arquivos.pack_propagate(True)
            self._pasta_detalhes_idx = idx
            marcar_pasta_aberta(idx)

            for widget in area_arquivos.winfo_children():
                widget.destroy()

            if cabecalho:
                linha_cabecalho = tk.Frame(
                    area_arquivos, bg=FUNDO_CARD
                )
                linha_cabecalho.pack(fill="x", pady=(0, 6))

                tk.Label(
                    linha_cabecalho, text=cabecalho,
                    bg=FUNDO_CARD, fg="white",
                    font=("Segoe UI", 9, "bold"), anchor="w"
                ).pack(side="left")

                if idx is not None:
                    def resetar():
                        caminhos = [c for _, c in lista_arquivos]
                        self.db.resetar_progresso(item_id, caminhos)
                        recarregar_acomp()

                        mostrar_arquivos_de(
                            lista_arquivos, cabecalho, idx,
                            animar=False
                        )
                        atualizar_cores_pastas()
                        atualizar_painel()

                    tk.Button(
                        linha_cabecalho, text="🔄 Resetar pasta",
                        command=resetar, bg="#555", fg="white",
                        bd=0, font=("Segoe UI", 8), padx=8, pady=2
                    ).pack(side="left", padx=10)

            linhas = []
            em_grade = len(lista_arquivos) >= MIN_EPISODIOS_GRADE
            celulas = []
            grade = None

            if em_grade:
                grade = tk.Frame(area_arquivos, bg=FUNDO_CARD)
                grade.pack(fill="x")

            botoes_arquivo.clear()

            for rotulo, caminho in lista_arquivos:
                if em_grade:
                    botao = tk.Button(
                        grade, text=f"▶ {rotulo}",
                        fg="white", bd=0, font=("Segoe UI", 9, "bold"),
                        padx=10, pady=5, anchor="w", justify="left",
                        highlightthickness=2,
                        wraplength=LARGURA_CELULA_EPISODIO - 40
                    )
                    botao.configure(
                        command=lambda c=caminho, b=botao, r=rotulo, p=idx:
                            abrir_e_marcar(c, b, r, p)
                    )
                    botao.bind(
                        "<Button-3>",
                        lambda e, c=caminho, l=lista_arquivos:
                            menu_arquivo(e, c, l))
                    botoes_arquivo[caminho] = (botao, rotulo, True)
                    estilizar_botao(caminho)
                    celulas.append(botao)
                    continue

                linha = tk.Frame(area_arquivos, bg=FUNDO_CARD)
                linha.pack(fill="x", pady=3)

                botao = tk.Button(
                    linha, text=f"▶ Abrir: {rotulo}",
                    fg="white", bd=0,
                    font=("Segoe UI", 9, "bold"),
                    padx=12, pady=5, anchor="w", highlightthickness=2
                )
                botao.configure(
                    command=lambda c=caminho, b=botao, r=rotulo, p=idx:
                        abrir_e_marcar(c, b, r, p)
                )
                botao.bind(
                    "<Button-3>",
                    lambda e, c=caminho, l=lista_arquivos:
                        menu_arquivo(e, c, l))
                botoes_arquivo[caminho] = (botao, rotulo, False)
                estilizar_botao(caminho)
                botao.pack(side="left")

                tk.Label(
                    linha, text=caminho,
                    bg=FUNDO_CARD, fg="#777777",
                    font=("Segoe UI", 8),
                    anchor="w", justify="left", wraplength=px(400)
                ).pack(side="left", padx=10, fill="x", expand=True)

                linhas.append(linha)

            if em_grade:
                def dispor_grade(event=None):
                    if not widget_existe(grade):
                        return

                    colunas = max(2, min(
                        MAX_COLUNAS_EPISODIOS,
                        grade.winfo_width() // LARGURA_CELULA_EPISODIO))

                    if getattr(grade, "_colunas", None) == colunas:
                        return

                    grade._colunas = colunas

                    for c in range(MAX_COLUNAS_EPISODIOS):
                        grade.columnconfigure(
                            c, weight=1 if c < colunas else 0,
                            uniform="ep" if c < colunas else "")

                    for n, botao in enumerate(celulas):
                        botao.grid(row=n // colunas, column=n % colunas,
                                   sticky="ew", padx=3, pady=3)

                    self.canvas.after_idle(
                        lambda: atualizar_scrollregion(self.canvas))

                grade.bind("<Configure>", dispor_grade)
                dispor_grade()

            def finalizar():
                if (
                    geracao_local != self._geracao_tela
                    or not widget_existe(area_arquivos)
                ):
                    return

                self.canvas.update_idletasks()
                atualizar_scrollregion(self.canvas)

                if animar:
                    # Pasta aberta por clique: a área desce suavemente.
                    animar_altura(altura_inicial, altura_natural())
                elif fracao is not None:
                    restaurar_scroll(self.canvas, fracao)

            area_arquivos.after_idle(finalizar)

        widgets_pasta = []

        def marcar_pasta_aberta(idx_aberta):
            for i, (botao, _) in botoes_pasta.items():
                if widget_existe(botao):
                    cor = COR_DESTAQUE if i == idx_aberta else FUNDO_CARD
                    botao.configure(
                        highlightbackground=cor, highlightcolor=cor)

        def mostrar_dica_pasta():
            tk.Label(
                area_arquivos,
                text="⬆ Clique em uma pasta acima para ver os arquivos.",
                bg=FUNDO_CARD, fg="gray", font=("Segoe UI", 9)
            ).pack(anchor="w")

        def alternar_pasta(lista, rotulo, idx):
            """Clicar na pasta aberta fecha; em outra, troca o conteúdo."""
            if self._pasta_detalhes_idx == idx:
                self._pasta_detalhes_idx = None
                marcar_pasta_aberta(None)
                animador_pasta.cancelar()
                altura_aberta = area_arquivos.winfo_height()

                def concluir_fechamento():
                    if (
                        geracao_local != self._geracao_tela
                        or not widget_existe(area_arquivos)
                        or self._pasta_detalhes_idx is not None
                    ):
                        return

                    area_arquivos.pack_propagate(True)

                    for widget in area_arquivos.winfo_children():
                        widget.destroy()

                    mostrar_dica_pasta()
                    self.canvas.update_idletasks()
                    atualizar_scrollregion(self.canvas)

                # Sobe até a altura da dica e então volta ao visual original.
                animar_altura(altura_aberta, 20, concluir_fechamento)
                return

            mostrar_arquivos_de(lista, rotulo, idx)

        if tem_pastas:
            for idx, (nome_grupo, arquivos_grupo) in enumerate(grupos):
                if not arquivos_grupo:
                    continue

                rotulo = nome_grupo or MARCA_ROTULO_OUTROS
                caminhos = [c for _, c in arquivos_grupo]
                completa = all(
                    c in acessados or c in assistidos for c in caminhos)

                botao = tk.Button(
                    frame_pastas,
                    text=f"📁 {rotulo} ({len(arquivos_grupo)})",
                    bg=COR_PASTA_COMPLETA if completa else COR_PASTA_NORMAL,
                    fg="white", bd=0,
                    font=("Segoe UI", 9, "bold"), padx=10, pady=6,
                    highlightthickness=2, highlightbackground=FUNDO_CARD,
                    highlightcolor=FUNDO_CARD,
                    command=lambda a=arquivos_grupo, r=rotulo, p=idx:
                        alternar_pasta(a, r, p)
                )
                widgets_pasta.append(botao)
                botoes_pasta[idx] = (botao, caminhos)

            organizar_em_linhas(frame_pastas, widgets_pasta)

            if (
                pasta_idx is not None
                and 0 <= pasta_idx < len(grupos)
                and grupos[pasta_idx][1]
            ):
                nome_grupo, arquivos = grupos[pasta_idx]
                mostrar_arquivos_de(
                    arquivos,
                    nome_grupo or MARCA_ROTULO_OUTROS,
                    pasta_idx,
                    animar=False,
                    preservar_scroll=False
                )
            else:
                mostrar_dica_pasta()
        else:
            diretos = [
                arquivo
                for _, arquivos in grupos
                for arquivo in arquivos
            ]
            mostrar_arquivos_de(
                diretos, animar=False, preservar_scroll=False
            )

        recomendados = self.db.recomendados(
            item_id, palavras_chave, generos
        )

        if recomendados:
            self._criar_linha_scroll(
                self.frame_scroll,
                "Recomendados para você",
                recomendados
            )
        else:
            tk.Label(
                self.frame_scroll,
                text="Nenhuma recomendação encontrada "
                     "(adicione palavras-chave/gêneros em comum "
                     "com outros itens).",
                bg=FUNDO, fg="gray",
                font=("Segoe UI", 10), wraplength=px(1000), justify="left"
            ).pack(anchor="w", padx=15, pady=(20, 10))

        mesmos = self.db.mesmos_participantes(item_id, participantes)

        if mesmos:
            self._criar_linha_scroll(
                self.frame_scroll,
                "Com os mesmos participantes",
                mesmos
            )

        if self._animar_entrada:
            self._animar_entrada_detalhes(detalhe, topo, info)

    DURACAO_ENTRADA_DETALHES_MS = 220
    DESLOCAMENTO_ENTRADA_PX = 12

    def _animar_entrada_detalhes(self, detalhe, topo, info):
        """
        Entrada escalonada: capa e título já aparecem; as demais seções do
        painel surgem em sequência (fade do texto + pequeno deslocamento
        vertical do painel) e as recomendações por último. Um único
        temporizador; sai sozinho se a tela for trocada.
        """
        if not CONFIG_ANIM.ativo("anim_transicoes"):
            return

        titulo = info.winfo_children()[:1]
        secoes = list(info.winfo_children()[1:])
        secoes += [
            w for w in self.frame_scroll.winfo_children() if w is not detalhe
        ]
        grupos = []

        for secao in secoes:
            rotulos = [
                w for w in [secao] + self._descendentes(secao)
                if isinstance(w, tk.Label) and not w.cget("image")
            ]
            grupos.append([(w, self._cor_hex(w, w.cget("fg"))) for w in rotulos])

        if not grupos:
            return

        fundos = {
            w: self._cor_hex(w, w.cget("bg")) for g in grupos for w, _ in g}

        for g in grupos:
            for w, _ in g:
                w.configure(fg=w.cget("bg"))

        n = len(grupos)
        escalonamento = 0.55           # fração do tempo usada no atraso
        desloc = self.DESLOCAMENTO_ENTRADA_PX
        geracao = self._geracao_tela

        def quadro(t):
            if geracao != self._geracao_tela or not widget_existe(detalhe):
                return

            try:
                detalhe.pack_configure(pady=(15 + int(desloc * (1 - t)), 15))

                for i, g in enumerate(grupos):
                    inicio = escalonamento * i / max(1, n)
                    local = max(0.0, min(1.0, (t - inicio) / (1 - escalonamento)))

                    for w, cor in g:
                        if widget_existe(w):
                            w.configure(fg=misturar_cor(fundos[w], cor, local))
            except tk.TclError:
                pass

        self._anim_entrada_detalhes = Animador(detalhe)
        self._anim_entrada_detalhes.rodar(
            self.DURACAO_ENTRADA_DETALHES_MS, quadro, chave="anim_transicoes")

    @staticmethod
    def _cor_hex(widget, cor):
        r, g, b = widget.winfo_rgb(cor)
        return "#%02x%02x%02x" % (r >> 8, g >> 8, b >> 8)

    @staticmethod
    def _descendentes(widget):
        achados = []

        for filho in widget.winfo_children():
            achados.append(filho)
            achados.extend(App._descendentes(filho))

        return achados


# ---------- Inicialização ----------

# Ícone do aplicativo (PNG 128x128 embutido: o programa segue em um arquivo só).
ICONE_PNG_B64 = (
    "iVBORw0KGgoAAAANSUhEUgAAAIAAAACACAYAAADDPmHLAAALyklEQVR42u2de6hlVR3HP7+19t7nMfc1r2JuWsiYGlEUNWh/6B/R"
    "X5m9bFLoj6JSKuxFD63+CMQkEAMRkV4kBIooZhlMFqUkoSYaavYwcpDUcWYc771zn+fsvdavP/baM2d0FOd6zr139l7fw7kX7rns"
    "dfZe3/V7r9+CiIiIiIiIiIiIiIiIiIiIiIiIiPpDRnFRVTVrfiMiPk5nRMR6SgBVFRFRVT0NmAJ0VFKmGjJcf1FEnqzGj9O6DlBV"
    "o6pdVU2cFr/TNYTT4glVTVS1o6o2zsZrRzJkHbwUyHAIcEAxzDGOAwdYgz0kIkUYL2ItCaCqRkS8qr4DeCeQ/2f5odOX/by1pMAI"
    "V6QiXpxJaU+r6ifD/fxXRB6svlec4tFLgBToAZ8FvgbwaO9u7nvhNsaTLdb50S1KEWtW3DxnTZ6z86xN77s1/PlO4GOABSIB1oAA"
    "ldE1B+RAX/K0M5lsN107hRo3wq9vaEmbtOgqsBzIOBOndR1sgLDiUkAVb5wWeC3wOjoCCAanBSpewthp+B4R60CApnk9yYhd3JfC"
    "i4iLBNgoAZTS64gSoIEr34qIU9UfAm8NhuYoQ98uqLUHROSaavxIgPWZfAMkqorHf9Rgzlwz+Y8fV9UfAamq+mFFPCMBTkzs++Dy"
    "oqoHgZ0DK3RUKIDEYF4IK3+odkAkwGs0+ESkUNUfAB8B8tsPXn3m8/2nkkw6VtGRGYOC2BVdkJ2dXeer6iNABvxYRK5X1VRE8kiA"
    "48cl/FDnocRO4O0As34/z/T+RduMiTI6V9dIIgtuhunO6RPAu8OfT3nJ94oEGIxHqGoWdOXKkF2nlUCs3GjaakmXTNooOkICGFrS"
    "hcJoUD9ZpYaGcv36LHtNHQ6Pv8jjn/P4fQ73lZClzIYoCUz5VhSPHvk9qnd5fWRw7OHFH2ohASS8bGmLpcDm6mEFw60fLZmaEkAQ"
    "Cu0zUzyP4pFycRYelyaSbQ/FKSnwjIgsxaKRGhFA8aSmzfP9p7jumU8fNQIkzeaKA+zecfnlZycXXl76UsXHVfWu4Mf3IglqpgJS"
    "aQ0QICGRDFNkGsR/lpDMxKKRGnsBg5a4x2MlZX++V57uPWb7fkWmkh3nBmPQAn8WkcWoDmoaCPLq6JpxHpq/iwfm70zm80Nc/tab"
    "rxz4l7cD/wjWdCRAHaEomXSxJgFVFpaWHF2KIAGiGqg7ASoj0avDq0MEO+DHS5z6BhDgGLWAw+NQVZz4NNgDwhCjapEAG1gddM0k"
    "BgsCFvaJSAwONYEAqp6W6XLf3C1M2jeII+fciYtuVNU58DmYr77ejFokwAZf/am0+OfiX/BaSE9XOH/r53eXnxqAb1JWM0cC1JkE"
    "HTOGiCHTHjP92WJbNq7eu2VjbHQDm2EEekQVrwUiUt13491BQ0QkQNMg4bZNmT52TSZAo2oCS4Mw46b93y4TSLTal07fsFdVhXJT"
    "6blN21SaNHH9zxeHUByZdCU1yXT4YCWqgIbASkoiGYmk5D53lAmhRkYEG1oWrgMvL+UbCd1FjKo2pulU4/cFtEw3KIYjmy9dlAAN"
    "kgNPr/ydRFJETFdVd1Gmi19sStOpxhJAMBTa5+f7vmp6uswpnTPf8uUdv/hr+Pge4P3h+eSRADVGx4xjNSPVTlU/mADz0QtoCDy+"
    "rBPASxD/tknPJW4OHbAIAJwWcHQ3UaqqPhKgAZNvwqOwkoCwHApG+rA+vY8jAdbQE7CSsuBmuHfml6any0wlb3yXql5NuaPoT8Dd"
    "kQC1NoQSFv0cf5j5uVn0s5yz9cM7z+Yj3wkfd0VkTyRA7VWAZSLZRuJTTJ55ytxAStn/MHoBTSCB06LsO4g3NKTvYG0kgByn1F8H"
    "fq6OEp6QIzBHhokE2Ihr15PrywN2lgQjyQmTwATBKBgE+lViSFXzSIANteoNfb/Em9pnceG2K/B4DAavBUYS7j98B/fP3c5Yshn3"
    "GlrWehwt02XvyqP8+LnLkkU3w3vHL/iiqn4iNL3eEcZIIgE2kBuXSout6Zte9tkmO4XHnZDkFgw9XWJ//pQcLg7ibG8LsMUeO+e1"
    "UQW1MAKrzL7DoSiF5mWmX4tVzZVgyKRNJh18rgr4wueeGu4krpURGF6KoiJC+VNEVkGCilSIiqKCHFtGEgmwgbmQmFQATCr0dZm+"
    "rgRymBOmgZEEQUgkDYalfUWvIxJgvTVBKe8PO1/ssybButb26eyMLZvsZp0r9ktPl06ABGVwaNHNcih/9ohhWRmaufZqQYI6EaAw"
    "mBS4PbHp54LbdtV5Uxd/DyhuO3BV+ujiH+mayWAYvjqcOjp2kkfm9/DQ/F0vf3CSkpp22cMvEmBDIa0CNx6fSTDq/KomqlQB9jiP"
    "qS52QC17BQ8EboYwS1rrJkJ1zwU4ypq+XDDeSlLm+2OHmFpLgEFMEpI6Pu0zVxykMDktuynsC4y9IuvbJay0A35LeZppfpp9zyc3"
    "bzllZ0s6/uGFPWbRz1abQyMBagobCjn2BEKcQdnv3/97+QFz2B3ESlJzDd9wFRC2erWB3Pm8gwhWEjyrCxFHApxkCKd79UUkP7a6"
    "N05+U7yAQfjgFTjBqMEeyftHAjQD45TlXa1clmXJz7Hs5xtPgCYUhVaNoL4AbAHchVu/e5uqf0uhub/lwPdNriurSBRFApwsdoCG"
    "308OGIdLR60BiRKgCQhxAQt4jzcC9P0KTUdjCCAivur8EXIEKhitykiaenRAU83gFiCpSW2hOYX2cZpHCdAgPAu0c1/ohN22I6cn"
    "irLkZhsXI2gUAao0sYicG+yC7LLpn81i6LyYP8d1z35m5CeBRhWwsWCr6qCTvbInEiAiEmCVyIFcVQsjCUaaFSJu+vZwMcZOAGzO"
    "ppgvDtGSNkYS2mZTI2yBJK5+fyOY9HA+P3ne1MW7LanOuQPy5NKDpNKqPQkaTYBwVtCXgkew9cNbv74b0P/1/imPL9xDlnRQdZEA"
    "dYaqtgDt099h1SAiLPm5xuQIYosYyEN4OK/mvEm1gtELGBAGlKnjXBVnxGLE1j5NHCXAsc8iAZKxbpf54kXK82YtmXRqawxGAhxN"
    "AT4NfBBwaT5x9mWn/PTKzLSLxxfuTe4//Cs22Ul8DQ3CxhNgoGBkkaMl5Pn29FQAPdB/mkL7tTUKow1w1BsQVW2ralIUxUSVI6jL"
    "NvAoAV6DJFDVQkQKLZ3/UDRSb3cwSoBX4EN4p2IEr+Ho+RoagpEArxAboDw0YgZPr2PHactYLbeSDVMFKOXmC4+igpHV9eU5kWVq"
    "wns4YlpEqhLy3wM7gHzXxAXf2DV+wdVW0v6vX7g2e3D+N4zZzbXxCIZJgFaQKG0ST0+XSLUVWrWNjgA9XSLX4R75FyKDK2FrWVHx"
    "S2oYIUyGtPIBngGeAPodNu88tfW2ibaMqaIyOgKUXcC2p28elXp8SZdJjQQ4zmrJw+/rgeuDS3UzsJsytLpWnka15XfYstmHaxeC"
    "JEasMdjQc0gjAQb96KAGco/fFvrpJutwL5NDvu4mqjBx6llwM9XB06tqRF1bAgQ/Og968w/BinasXb/9aqx7B1bu6135AI8CdwL9"
    "KZ0+Z9f4h97cMeP+qeW/mSU3d9KTYKgrNBy9iohcswECO25I93JnIACqegNwCdD/xb5vdQ8XB6Ul6UntGo5ERFeHMK/TPfnXO/kv"
    "uZfSsym7jJxqTZoCqc0MuhxtgFdbPbVwlINL2Auq7Sbvi8eNSfLZlYOXtNqtae2rnszJgpgLODF1cAdwB8CVe8//wNjk2PRy3vMi"
    "1o5ubIuVBMF4ygjlUD2dSIATUwfJXQ//JLvgPZcWV+w9L3PFIj2XM8r9hNYkzBcvomlugkcy6OlIJMDaSoLiHr0HESkeX7hXk8Ti"
    "uqPeUibOkduOGf8rcC1l48vHwoeve0tzbJe1CikQUsb3A7vWwNWtgmm3isinog2wQeBx4wZr1yDOYcN4W1U1ATJgpdrpHCXA2ksA"
    "CUGvM4JO1hE/x+r6syKytxo/zkQEUQKsryRY80DXsMR+RERERERERERERERERERERERERNPwf+evxOIHABUsAAAAAElFTkSuQmCC"
)
ID_APP_WINDOWS = "NetflixDeArquivos.Catalogo"


def ocultar_console_proprio():
    """
    Windows: ao abrir o .py com duplo clique (python.exe), o sistema cria
    uma janela de console só para o programa. Se este processo é o único
    dono dela, ela é fechada e o app abre numa janela só. Se o programa foi
    iniciado de um terminal (cmd/PowerShell compartilhado), nada muda.
    Dica: renomear para .pyw também evita o console desde o início.
    """
    if os.name != "nt":
        return False

    try:
        import ctypes

        kernel = ctypes.windll.kernel32
        lista = (ctypes.c_uint * 4)()

        if kernel.GetConsoleProcessList(lista, 4) != 1:
            return False

        if not kernel.FreeConsole():
            return False

        # Sem console, print/stderr não podem escrever em handles mortos.
        for nome in ("stdout", "stderr"):
            if getattr(sys, nome, None) is not None:
                setattr(sys, nome, open(os.devnull, "w", encoding="utf-8"))

        return True
    except Exception:
        return False


def aplicar_icone(root):
    """Ícone da janela (e da barra de tarefas) para todas as janelas."""
    try:
        if os.name == "nt":
            import ctypes

            # Agrupa na barra de tarefas com o ícone do app, não o do Python.
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID(
                ID_APP_WINDOWS)
    except Exception:
        pass

    try:
        root._icone_app = tk.PhotoImage(data=ICONE_PNG_B64)
        root.iconphoto(True, root._icone_app)
        return True
    except tk.TclError:
        return False


def main():
    ocultar_console_proprio()
    root = tk.Tk()

    if os.environ.get("NETFLIX_ESCALA"):
        # Escala manual: os textos acompanham as capas.
        root.tk.call("tk", "scaling", ESCALA_TELA * 96 / 72)
    aplicar_icone(root)

    def mostrar_erro_callback(tipo, valor, tb):
        erro = "".join(traceback.format_exception(tipo, valor, tb))

        janela = tk.Toplevel(root)
        janela.title("Erro no programa")
        janela.geometry(px_geo("750x450"))

        ttk.Label(
            janela,
            text="Ocorreu um erro. Copie os detalhes abaixo:",
            foreground="red"
        ).pack(anchor="w", padx=10, pady=10)

        texto = tk.Text(janela, wrap="word")
        texto.insert("1.0", erro)
        texto.pack(fill="both", expand=True, padx=10, pady=10)

    root.report_callback_exception = mostrar_erro_callback

    try:
        os.makedirs(PASTA_CAPAS, exist_ok=True)
        app = App(root)
        root.after(1500, app.tarefas_de_inicio)
        root.mainloop()
    except Exception:
        erro = traceback.format_exc()

        try:
            root.destroy()
        except tk.TclError:
            pass

        janela_erro = tk.Tk()
        janela_erro.title("Erro ao iniciar o programa")
        janela_erro.geometry(px_geo("750x450"))

        tk.Label(
            janela_erro,
            text="Ocorreu um erro ao iniciar. Copie o texto abaixo:",
            font=("Segoe UI", 10, "bold"),
            fg="red"
        ).pack(pady=10)

        texto = tk.Text(janela_erro, wrap="word")
        texto.insert("1.0", erro)
        texto.pack(fill="both", expand=True, padx=10, pady=10)

        janela_erro.mainloop()


if __name__ == "__main__":
    main()
