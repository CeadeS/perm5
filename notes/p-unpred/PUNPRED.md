# Stück 6 — Ast P-UNPRED (arXiv:2611.05956v1, Agarwala–Dorfman)

Stand 2026-12-25. Quelle: v1-PDF (73 S.), lokal per pypdf in Text umgewandelt und
vollständig gelesen (Abschn. 1–8, Anhänge A–C, AI-Disclosure Abschn. 9).
Kein Lean-Nachbau von Thm. 1.5 (existiert auf prove2.me).
Vorab ausgeschlossen (nicht erneut untersucht): NC^0, affine, konstanter
F_2-Grad — Black-Box in FL über k-weise Unabhängigkeit / ε-biased / Viola.

**Gate-Ergebnis: PRUNE.** Barriere S65 („Legitimitäts- und Zählwand“) unten.
Zwei kleine, korrekte Nebenergebnisse (N1, N2); sie erfüllen GO(i) für LTF/ROBP
formal, sind aber Standardtechnik (bedingte Erwartung + Zählen) und enden genau
an der bekannten Zählgrenze — kein Hebel Richtung CL ⊆ P oder Schaltkreisschranken.

---

## 1. Volltext-Audit

### 1.1 Definitionen (wörtlich nachgeprüft)

- **Mittelbit-Prädiktor** (Def. 2.2): P : {0,1}^{n−1} → {0,1} an Index ind;
  P gewinnt auf s, falls P(s_{−ind}) = s_ind.
  **Nächstbit-Prädiktor** (Def. 2.1): P : {0,1}^{ind−1} → {0,1}, liest nur das Präfix.
- **Vorteil** (Def. 2.3): adv_D(P) = max{0, succ_D(P) − 1/2} — *einseitig*.
- **UNPRED** (Def. 2.4): Eingabe n, m (unär), ε = 1/r (r unär), Schaltkreise
  P_1..P_m mit Indizes. Ausgabe: nichtleere Multimenge S ⊆ {0,1}^n mit
  adv_{U(S)}(P_j) < ε für alle j. Zufällig: |S| = O(log m/ε²) reicht (Chernoff).
  UNPRED_C: Prädiktoren in Klasse C; UNPRED^OP: nur Orakelzugriff;
  NextBitUNPRED: Nächstbit-Prädiktoren.
- **Lemma 2.5 (Mittelung):** adv_{U(S)}(P) < ε ⇒ ∃ s ∈ S, auf dem ein zufälliger
  Prädiktor der Familie mit W. < 1/2 + ε gewinnt. Das ist die einzige Art, wie
  UNPRED-Lösungen in Reduktionen benutzt werden.
- **D2P:** Yaos Distinguisher→Predictor (next-bit) ist probabilistisch bzw. bei
  [LPT24] nicht-uniform; ein *deterministischer* Next-bit-D2P mit poly. vielen
  Prädiktoren würde derandomisieren, weil NextBitUNPRED ∈ FP ([GW00, LPT24],
  sogar orakelweise). Die Arbeit liest Thm. 1.5 als *Mittelbit*-D2P für
  SearchCL. Eine formale Brücke D2P → Schaltkreisschranken gibt es in der
  Arbeit **nicht**; die Schaltkreisverbindung ist nur Thm. 1.6: Jeder
  FP-Algorithmus muss Schaltkreiseigenschaften ausnutzen, weil
  UNPRED^OP deterministisch exp(Ω(√n)) Anfragen braucht (Kor. 5.4, Adversary =
  gierige Online-Orientierung des Hyperwürfels, Anh. A).

### 1.2 Die Kette in Thm. 1.5 und welche Schaltkreisklasse sie erzeugt

SearchCL → FastCatTape(M, p_M) → LossyCoding [CLMP25, Thm. 4.19] → WeakExcess
(Thm. 4.18) → UNPRED (Thm. 4.8).

- **WeakExcess** (Def. 4.3): deterministischer Hyperwürfel-Digraph auf {0,1}^n,
  Labels ℓ = O(log n) Bit, jede Kante kippt höchstens Bit ind(l); gegeben als
  Schaltkreis EdgeExists(v, l). Gesucht v mit out(v) ≥ in(v).
- **WeakExcess → UNPRED** (Def. 4.5, Lemma 4.6): je Label zwei Prädiktoren
  P_{l,b} = „zeige auf den Kopf der l-Kante zwischen s^{ind,0} und s^{ind,1}“,
  sonst b. Exakte Identität: Pr_{l,b}[P_{l,b} gewinnt auf s] = 1/2 + (in(s) −
  out(s))/2^{ℓ+1}. Mit ε = 2^{−ℓ−1} liefert Lemma 2.5 ein s mit in ≤ out.
  Prädiktor = 2 Kopien von EdgeExists + O(1) Gatter.
- **LossyCoding → WeakExcess** (Def. 4.14, Lemma 4.16): Knoten = Inhalt des
  read-write-Bandes der in-place-Maschine M' für D_ext, Label = restlicher
  Zustand ∘ b. Kanten nur aus den Läufen von M' ab C(y)∘b für **y ∈ NonSol(C,D)**.
  Nicht-Lösungen y sind Ende von 2 Läufen (b = 0, 1), Start von ≤ 1 ⇒ in > out.
- **EdgeExists** (Beweis Thm. 4.18): simuliere M' ab Konfiguration (v, l) bis
  zum Halt (≤ T = poly Schritte) → Endband z; prüfe z ∈ NonSol (C und D
  auswerten); simuliere M' ab C(z)∘b und prüfe, ob (v, l) besucht wird.

**Erzeugte Klasse: allgemeine P-uniforme poly-große Schaltkreise, Tiefe Θ(T)**
(T = Laufzeit der in-place-Simulation des CL-Dekompressors, plus C).
Nicht TC^1.

**Warum die Lücke klafft:** Kor. 1.4 (UNPRED_{TC^1} ∈ SearchCL) braucht
Prädiktoren, die eine CL-Maschine selbst auswerten kann — TC^1 ⊆ CL [BCK+14],
P ⊆ CL ist unbekannt. Thm. 1.5 erzeugt aber P/poly-Prädiktoren. Die Autoren
schließen die Lücke formal nur über die uniforme Variante UNPRED_L (Anh. C:
Prädiktoren = „restorable partial in-place“-Maschinen); **Thm. C.3/C.4 sind
ohne Beweis angegeben** („in a previous draft“). Außerdem reduzieren sie alle
*bekannten* SearchCL-Probleme direkt auf UNPRED_{TC^1}: BipMATCH, lineare
Matroid-Intersection, MATCH über BlockLossyCoding (Abschn. 8), GraphSparsification
auf NextBitUNPRED_{TC^1} (Abschn. 7).

Audit-Notizen:
- Rechnungen in Lemma 3.1/3.2/Thm. 3.3, Lemma 4.6, Obs. 4.15, Lemma 4.16,
  Lemma 8.3 nachgerechnet: korrekt. Bei Lemma 8.3 hat die PDF-Extraktion die
  Klammern verloren; gemeint ist χ_j + (1 − χ_{j−1})/2 < 1/2 + ε.
- Thm. 4.19 ist eine Umformulierung von [CLMP25, Thm. 3.1] („by unpacking and
  repackaging definitions“); nicht im Text verifiziert.
- AI-Disclosure: Abschn. 4 entstand mit ChatGPT (36 Prompts, ~35,5 h); ein
  früherer, zu starker Beweis (ZPP ≤ UNPRED) beruhte auf einem Fehler in einer
  ungenannten Arbeit. Erst gelang ChatGPT der eingeschränkte Fall:
  C, D in Tiefe O(log n), Breite n + O(log n), Fan-in 2 → UNPRED_{TC^1}.
  Genau das passt zu S65(a) unten.

### 1.3 Offene Probleme der Autoren (wörtlich nummeriert)

- 1.2 CL ⊆ P? · 1.7 CL ⊆ NC? · 1.8/6.1 FL^CL = SearchCL? ⇔ 1.10/6.6 StableCL = SearchCL?
- 1.14 UNPRED ∈ FP? · 1.15 UNPRED_{NC^1} ∈ FP? (erster Algorithmus, der nicht
  black-box ist) · 1.16 NextBitUNPRED_{TC^1} ∈ NC? · 1.17 NextBitUNPRED_{NC^1} ∈ NC?
- 1.18 UNPRED_{TC^1} ∈ StableCL? · 1.19 nicht-restaurierbarer SearchCL-Algorithmus
  für UNPRED_{TC^1} (Kor. 6.9: restaurierbar + stabil ist unmöglich, Zählargument).
- 1.20 effiziente Mittelbit-D2Ps für Algorithmenklassen (vgl. [DMOZ26]).

---

## 2. White-Box-Grenze oberhalb von FL

### 2(a) Abhängigkeitsgraph G_dep

G_dep: Knoten [n], Kante u → i, falls ein Prädiktor an Index i Bit u liest.
Next-bit ⇔ G_dep respektiert die Ordnung 1 < … < n (azyklisch).

**N1 (Future-Width-Algorithmus, neu, elementar).** Für eine Ordnung π von [n]
und einen Prädiktor P an Index i sei Fut_π(P) die Menge der von P gelesenen
Bits, die in π nach i kommen; w_π = max_P |Fut_π(P)|. Dann löst ein
deterministischer Orakelalgorithmus UNPRED^OP in Zeit poly(n, m, 1/ε) · 2^{w_π}.

*Beweis.* Pessimistischer Schätzer über k = ⌈ln(2m)/(2ε²)⌉ unabhängige Strings,
Φ = Σ_j ∏_t (1 + (e^λ − 1) q_{j,t}) · e^{−λ(1/2+ε)k}, e^λ = (1/2+ε)/(1/2−ε),
q_{j,t} = Pr[P_j gewinnt auf s^t | bisher gesetzte Bits]. Bits werden in
Reihenfolge π gesetzt. Solange s^t_i offen ist, gilt q = 1/2 *exakt* (s_i ist
uniform und unabhängig vom Rest — hier steckt die Form x_i ⊕ P(x_{−i})). Ist
s^t_i gesetzt, sind alle vor i gelesenen Bits gesetzt; offen sind nur Bits aus
Fut, also q exakt durch 2^{|Fut|} Orakelaufrufe. Φ_0 ≤ m·e^{−2ε²k} < 1/2, Φ
fällt nicht, am Ende Φ < 1 ⇒ #Gewinne_j < (1/2+ε)k für alle j. ∎

Spezialfälle (alle Black-Box in FP, sobald die Breite O(log n) ist):
- w = 0: Next-bit, rekonstruiert GW00/LPT24 (der Schätzer ist der aus Abschn. 7.3).
- **Kleines Feedback Vertex Set F:** π = topologische Ordnung von G_dep − F,
  F ans Ende ⇒ w_π ≤ |F|.
- **Kleine starke Zusammenhangskomponenten** (Blöcke der Größe ≤ b):
  Kondensations-Ordnung ⇒ w_π ≤ b − 1. Kombiniert: |F| + max SCC(G − F).

**Untere Schranke (passend bis auf √ im Exponenten).** Bettet man die
Adversary-Instanz aus Thm. 5.3 auf f Koordinaten ein (f Prädiktoren, die je
alle anderen f − 1 Kernbits lesen; G_dep ⊇ K_f, also w_π ≥ f − 1 für jedes π),
erzwingt das exp(Ω(√f)) Anfragen. Laut den Autoren lässt sich [HN18] zu
exp(Ω(h)) anpassen; dann wäre die Schranke 2^{Θ(f)}, also scharf.
→ Die Black-Box-Komplexität von UNPRED^OP wird von der Future-Read-Breite
bestimmt: polynomiell bei O(log n), superpolynomiell bei ω(log² n)
dichtem Kern. Lücke log n … log² n (bzw. keine bei HN18-Anpassung).

Sanity-Check: `futwidth.py` (Zufallsinstanzen n ≤ 12, m ≤ 24, w ≤ 3, ε = 0,2,
zwei Seeds, 60/60 ok, Log `futwidth.log`).

**Struktur von G_dep in Thm. 1.5:** P_{l,b} an Index ind(l) = Kopfposition in l;
EdgeExists simuliert M' ab (v, l) über das ganze Band und wertet C auf dem
Endband aus ⇒ generisch liest jeder Prädiktor alle n − 1 übrigen Bits; jeder
Index trägt ~2^{ℓ+1}/n Prädiktoren. G_dep ist vollständig, w_π = n − 1 für jedes
π. In Abschn. 8 (BlockLossyCoding) liest P_{itjb} alle anderen Blöcke ⇒
ebenfalls vollständig zwischen Blöcken. Zwangsläufig: Nach N1 müssen Instanzen
aus einer harten Reduktion unendlich oft w_π = ω(log n) für alle π haben.

### 2(b) Schwache Klassen jenseits polynomieller PRGs

**N2 (Zähl-Transfer).** Ist C abgeschlossen unter Restriktionen und gibt es
einen deterministischen poly(n, 1/δ)-Algorithmus, der Pr_x[c(x) = 1] für
c ∈ C additiv bis auf δ approximiert, dann ist UNPRED_C ∈ FP.

*Beweis.* Wie N1, aber q_{j,t} (für gesetztes s_i) = Pr[P_j|_ρ = s_i] über den
Zähler mit δ = 1/(100·λ·n·k²). Ein Fehler δ in einem Faktor ändert das Produkt
relativ um ≤ (e^λ − 1)δ; über nk Schritte bleibt Φ < 1. ∎

Folgerungen, Stand nach meinem Kenntnisstand (Zitate nicht neu geprüft):
- **ROBP** (read-once, beliebige Ordnung, poly. Breite): exaktes Zählen per DP
  ⇒ **UNPRED_ROBP ∈ FP**. Black-Box bekannt nur quasipoly (Nisan-PRG).
- **LTF** (ganzzahlige Gewichte binär, ε = 1/poly): deterministisches FPTAS für
  Knapsack-Zählen (Štefankovič–Vempala–Vigoda; Gopalan–Klivans–Meka–
  Štefankovič–Vempala–Vigoda); negative Gewichte per x_i ↦ 1 − x_i ⇒
  **UNPRED_LTF ∈ FP**. PRGs für Halbräume haben Seed ω(log n) bei ε = 1/poly,
  ergeben also kein FP.
- **DNF, AC^0:** deterministisches approximatives Zählen nur quasipolynomiell
  ⇒ UNPRED_DNF, UNPRED_{AC^0} in Quasipoly-Zeit (auch Black-Box über
  polylog-weise Unabhängigkeit, Braverman). FP offen.
- **AC^0[2], NC^1, TC^0 ab Tiefe 2:** kein nichttriviales deterministisches
  Zählen bekannt (exaktes Zählen für NC^1 ist #P-hart). Die Methode endet hier.

**Umgekehrte Richtung (CAPP_C ≤ UNPRED_C?): nein, aus strukturellem Grund.**
Eine UNPRED-Lösung beschränkt nur „ein Bit gegen den Rest“. Um daraus
Dichten Pr[c = 1] abzulesen, braucht man den Hybrid- bzw. D2P-Schritt:
Prädiktoren c(x_{<i}, b, r) mit *von S abhängigem* Suffix r. Eine
lösungsunabhängige, polynomielle Prädiktorliste dafür ist genau der
deterministische Next-bit-D2P, der derandomisieren würde ([LPT24]: nur
nicht-uniform bekannt). Die einzige Härtebrücke der Arbeit (WeakExcess →
UNPRED) erzeugt UNPRED_{C∧¬C} aus WeakExcess_C; die natürlichen Quellen
von WeakExcess (LossyCoding) brauchen aber Trajektorien-Schaltkreise, siehe
S65(a). Für DNF/AC^0 gibt es daher keinen Härtetransfer.

---

## 3. Lücke TC^1 vs. P/poly in Thm. 1.5

Frage: Lässt sich die Reduktion so führen, dass die Prädiktoren in TC^1 liegen?
Dann wäre UNPRED_{TC^1} mit Kor. 1.4 SearchCL-vollständig unter ≤_P.

Zwei Zwangsbedingungen des Excess-Wegs:

- **W1 (Label-/Zustandsbedingung).** #Prädiktoren = 2^{ℓ+2} und ε = 2^{−ℓ−1}
  ⇒ ℓ = O(log n) ⇒ der Dekompressor muss in-place mit O(log n) Zusatzzustand
  laufen (inplaceFL). Ein NC^1-Dekompressor mit poly. vielen Zwischendrähten
  hätte poly-Bit-Labels, also exponentiell viele Prädiktoren.
- **W2 (Legitimitätsbedingung).** Lemma 4.6 ist eine *exakte* Identität für
  jeden Knoten, und S ist eine beliebige gültige Lösung ⇒ die Prädiktoren
  müssen auf **allen** Eingaben exakt sein. Die Soundness (Lemma 4.16) braucht
  Kanten nur entlang *legitimer* Läufe (Start C(y)∘b mit y ∈ NonSol).
  Schon auf Startkonfigurationen gilt
  EdgeExists(C(y)∘b, σ_start) = [y ∈ NonSol(C, D)] ∧ [erster Schritt ändert das Band];
  der Schaltkreis muss also D(C(y)) = y entscheiden, d. h. die T-Schritt-Simulation
  des CL-Dekompressors ausführen.

Geprüfte Varianten, alle scheitern an W2:
- *Voller Konfigurationsgraph* (alle Schritte aller Konfigurationen): EdgeExists
  wird lokal (ein TM-Schritt, NC^0), aber in − out(v) = Σ_{c ∈ F_v}(indeg(c) − 1)
  + #Halt(v) zählt Verschmelzungen und Quellen von Müll-Konfigurationen; für
  bijektive Maschinen ist jeder Knoten balanciert. Die Soundness bricht.
- *Läufe aus allen Starts* (ohne NonSol-Filter): für injektives D wäre
  in − out = +1 auf range(D), −1 sonst (WeakExcess-Lösung ⇒ Avoid(D)) und der
  Kompressor überflüssig. Aber EdgeExists braucht den Start w, also das
  Invertieren von D oder eine Rückwärtssimulation über T Schritte. Gleiche Tiefe.
  Nicht-injektives D verletzt die Determinismusbedingung (Def. 4.2).
- *Zeitstempel im Label* (t ≤ T passt in O(log n) Bit): Legitimität von
  (v, σ, t) erfordert weiter die Simulation über t Schritte.

Positiv geht es genau dann, wenn die Legitimität lokal wird:
- Register-/transparente Programme (BCKLS-Typ): jeder Bandinhalt bei
  Programmzähler t ist legitim; R_t^{−1} ist eine Komposition von
  O(Tiefe) Vollprogrammen, also in NC.
- Ebenso geschichtete Dekompressoren mit Tiefe O(log n) und Breite n + O(log n).
  Das ist genau der Fall, den ChatGPT laut AI-Disclosure gelöst hat, und
  Abschn. 8 (BlockLossyCoding).

**Hindernis (exakt):** Für die CLMP25-Instanz einer *allgemeinen* CL-Maschine M
ist der Dekompressor die p_M-Schritt-Simulation von M. Die Legitimität ihrer
Konfigurationen ist nicht als TC^1 (oder NC) bekannt. Allgemeine in-place-
Maschinen mit Advice (Toffoli-Schaltkreise auf dem Band plus Ancilla-Bits)
simulieren beliebige poly-große Schaltkreise, Trajektorien sind also im
Allgemeinen P-vollständig. Für CL-Maschinen ist die Frage offen und
CL-vs-NC-artig (Problem 1.7). Die Lücke steckt strukturell fest, solange der
Weg über eine exakte Excess-Identität auf legitimen Läufen geht.

---

## 4. D2P-Hebel Richtung Schaltkreisschranken (GO(iii))?

Nein.
- UNPRED ∈ FP ⇒ SearchCL ⊆ FP ⇒ CL ⊆ P. Daraus folgt keine bekannte
  Schaltkreisschranke (CL ⊆ ZPP, und P = ZPP gibt keine).
- Korten-artig (LossyCoding/Avoid ∈ FP ⇒ harte Wahrheitstabellen) scheitert
  an W1: Die Kette verlangt in-place-Dekompressoren mit O(log n) Zustand. Ein
  Wahrheitstabellen-Generator (Beschreibung → Tabelle) ist nicht in-place
  berechenbar, weil er die Beschreibung bis zum Schluss braucht, während er die
  Tabelle schreibt. (Das ist ein Hindernis, kein Unmöglichkeitsbeweis.)
- Mit poly(N) aufgelisteten Prädiktoren auf N = 2^k Bit erreicht man nur Klassen
  der Größe O(log N/log log N); trivial.

---

## Barriere S65 — „Legitimitäts- und Zählwand“ (UNPRED)

(a) **Reduktionsseite.** Der einzige bekannte Weg SearchCL ≤ UNPRED geht über
eine exakte lokale Excess-Identität (Lemma 4.6) auf einem Hyperwürfel-Digraphen
mit O(log n)-Bit-Labels. W1 erzwingt in-place-Dekompressoren, W2 erzwingt, dass
die Prädiktoren die Legitimität von Konfigurationen entscheiden: Zugehörigkeit
zu T-Schritt-Läufen, schon auf Startkonfigurationen [D(C(y)) = y]. Damit ist
ihre Tiefe ≈ T. TC^1 erreicht man nur, wo Legitimität lokal ist (transparente
Register-Programme, log-tiefe in-place-Schichten = alle bisher bekannten
CL-Algorithmen). Für allgemeine CL-Maschinen bräuchte man NC-Legitimität von
CL-Trajektorien (offen, Problem-1.7-artig).

(b) **Algorithmenseite.** Alle bekannten FP-Verfahren für UNPRED (GW00/LPT24,
N1, N2) sind bedingte Erwartung mit exakt oder approximativ berechneten
bedingten Erfolgswahrscheinlichkeiten. Sie brauchen das Zählen der Prädiktoren
über ihre „zukünftigen“ Variablen. Reichweite: Future-Breite O(log n)
(Black-Box, scharf bis auf √ durch Thm. 5.3) oder restriktionsabgeschlossene
Klassen mit deterministischem Zählen (ROBP, LTF). Ab AC^0[2]/NC^1 gibt es kein
solches Zählen. Problem 1.15 (NC^1) braucht daher eine nicht-zählende Idee.

(c) **Härteseite.** CAPP_C ≤ UNPRED_C würde einen deterministischen,
lösungsunabhängigen D2P mit poly. vielen Prädiktoren verlangen. Genau dieser
Schritt ist der Kern der Derandomisierung ([LPT24]: nur nicht-uniform). Für
DNF/AC^0 gibt es keinen Härtetransfer; die WeakExcess-Brücke führt zurück zu (a).

Verdikt: P-UNPRED abgehakt. N1/N2 bleiben als Bemerkungen (sie würden in eine
kurze Note passen, tragen aber keinen Ast).
