# Stück 7 — Ast P-NEG: die 1-NOT-Gatter-Klippe

Stand 2026-12-25. Verdikt: **PRUNE** (Barriere **S66 „Kapazitäts-/Exzesswand“**), mit
Nebenergebnissen E1–E5 (zwei davon erfüllen GO(i)/(ii) formal, sind aber Erschöpfungsargumente).

## 0. Quellen und Zugriff

Alle Quellen als PDF lokal mit pypdf in Text umgewandelt und vollständig gelesen (Scratchpad, `python3 -I`).

| Quelle | Zugriff |
|---|---|
| Kardeş, *Nearly Optimal Negation Bounds for Monotone Boolean Functions*, arXiv:2612.00464v1 (16 S.) | PDF, vollständig |
| Cruz, *A single-output reduction for circuits with few negations*, ECCC TR26-361 | **nicht erreichbar**: ECCC liefert seit heute 503 („updating our web servers“), kein arXiv-Spiegel gefunden. Inhalt des Kernlemmas gesichert über Thompson, Lemma 5 (Aussage *und* Beweis, zitiert als „Cruz [11, Lem. 1 und Thm. 2]“); deckt sich Zeile für Zeile mit meiner unabhängigen Rekonstruktion (§2.1). Cruz' Korollar 5 (Matching-Disjunktion, q > L − 8 log⌈L⌉) nur aus Thompson bekannt. |
| Thompson, *Negation bounds for CLIQUE via edge packing*, alphaXiv 2612.clique-negation-bounds-edge-packing, Zenodo 10.5281/zenodo.25165298 (16 S.) | PDF, vollständig. Unabhängiger Forscher, laut AI-Erklärung „ChatGPT contributed substantially“ zu Konstruktionen und Beweisen. Die alphaXiv-Kurzfassung („nearly one negation per edge-input bit“) ist irreführend: gemeint ist q ≥ L − o(L) mit L = log₂ N. |
| Andrades, *Circuit complexity of CLIQUE with a logarithmic negation budget*, arXiv:2611.41792v1 (12 S.) | PDF, vollständig (zusätzlich gefunden; von Thompson zitiert) |

## 1. (a) Sezierung von Kardeş

Notation: L_{≤r}(f) = minimale Größe mit ≤ r NOT-Gattern; d(f) = maximale Zahl der Abfälle (1→0) entlang
aufsteigender Ketten; Markov: I(f) = ⌈log₂(d(f)+1)⌉; Fisch(n) = ⌈log₂(n+1)⌉.

### 1.1 Die Bausteine

* **Lemma 2.1 (rekursive Majorität).** T₀ = h, T_{j+1}(X,Y,Z) = Maj₃(T_j(X), T_j(Y), h(Z)); dann L_{≤j}(T_j) ≥ L_{≤0}(h).
  Beweis: Eingang g des ersten NOT ist monoton und kleiner als L_{≤0}(h), also g(1,0,Z) ≠ h(Z). Je nach
  Richtung der Abweichung X = 1 bzw. Y = 0 setzen: Das NOT wird konstant, ein T_j-Ast überlebt. 2^{j+1} − 1 Kopien von h.
* **Thm 2.3 / 1.1 (P):** h = bipartites perfektes Matching k×k, L_{≤0} ≥ 2^{c√k} (Rao 26); k = (log n)^{2+δ},
  m = k² Bits pro Kopie ⇒ **log n − (4+ε) log log n**. Der Verlust ist genau log m, also (1/α) log log n mit
  dem Monoton-Exponenten α = 1/4 (2^{m^{1/4}}) von Matching *in Eingabebits*.
* **Thm 3.2 (NP-vollständig):** Harnik–Raz-Saat (2^{Ω(√m/log m)}, CKR22), HALF-CLIQUE an der Wurzel (Lemma 3.1) ⇒
  log n − 2 log log n − (2+ε) log log log n.
* **Thm 4.2 (HALF-CLIQUE):** T_j(Matching) als monotone Projektion von CLIQUE (Karp-Verträglichkeitsgraph) ⇒
  log w − (4+ε) log log w. Kor. 4.3 an der Amano–Maruoka-Schwelle: Θ(√log m · log log m), *begrenzt durch die Cliquengröße*
  (Teilezahl q ≤ k).
* **Thm 5.2:** jede monotone P/poly-Familie mit ⌈log n⌉ − c NOTs (Dunne-Pseudokomplemente auf Blöcken konstanter Breite D = 2^c,
  Größe n^{D+O(1)}, Fischer-Inverter nur auf den K − 1 inneren Schwellen).

### 1.2 Thm 1.4(i) = Thm 6.1: wie die 2^{Ω̃(n^{1/4})} entsteht

**Lemma 6.2 (Paritätserschöpfung).** F_{h,r}(x) = [|x| gerade] für |x| ≤ a := 2^{r+1} − 3, sonst h(x), mit h monoton. Dann gilt:
1. d(F) = 2^r − 1, also I(F) = r.
2. *Jede* Schaltung mit ≤ r NOTs hat **alle NOT-Ausgänge ≡ 0 auf |x| ≥ a**.
   Begründung: Der NOT-Vektor z_C ist entlang von Ketten lexikografisch fallend; jeder Abfall von F erzwingt
   einen strikten lex-Abfall; bei Gewicht a sind alle 2^r − 1 Abfälle verbraucht, also z = 0^r.
3. Damit L_{≤r}(F) ≥ L_{≤0}(h|_Q) für jeden Teilwürfel Q ⊆ {|x| > a}.

Instanz: n = 2^m − 1, r = m − 2, h = Cliquenprädikat; Q = „alles 1 außer den Kanten in V, |V| = Θ(√n)“, also
F|_Q = H_v. Błasiok–Meierhöfer liefern 2^{Ω̃(√u)} mit u = Θ(√n), also **2^{Ω̃(n^{1/4})}**. NP-Vollständigkeit über Padding.

**Kernbefund:** Die Schranke bei Fisch(n) − 2 ist eine *monotone* Schranke in Verkleidung. Die Parität verbraucht
das Abfall-Budget der NOT-Gatter vollständig, und oberhalb von a ist die Schaltung buchstäblich monoton.

Die exakte Negationsschranke für monotone Funktionen in P ist Thm 2.3: log n − (4+ε) log log n.
Sie liegt nicht bei Fisch − 2; Fisch − 2 ist nur mit *nicht-monotonen* Funktionen erreichbar.

### 1.3 Thm 1.4(ii) = Thm 6.3 / Kor. 6.4: wie die Äquivalenz entsteht

Unter NP ⊆ P/poly sei M = 2^{Fisch−1} und
* d_x = maximale Zahl der Abfälle bis x,
* j(x) = ⌈(|x|+1−f(x))/2⌉,
* Rang R = max(j − 1, d_x).

R ist monoton, wächst bei jedem Abfall strikt und hat ≤ M Niveaus zu je ≤ 5 Schichten.
* Die Schwellen [d_x ≥ t] liegen in NP, also nach Annahme in P/poly.
* Lemma 5.1 macht T_t und G_t monoton polynomiell.
* f = ⋁_t (G_t ∧ ¬T_{t+1}).
* Fischer-Inverter auf M − 1 Schwellen: ⌈log M⌉ = Fisch − 1 NOTs.

Die Rückrichtung nutzt die monotone NP-vollständige Familie aus Thm 3.2.

### 1.4 Der Schnitt: wo (i) reißt — Exzess statt „Fisch − c“

Die Buchhaltung beider Beweise läuft nur über eine Größe, die **Abfall-Kapazität** N der NOT-Struktur:
* N ist die maximale Zahl der Zustandswechsel des NOT-Vektors entlang einer Kette.
* Unbeschränkt gilt N = 2^r − 1 (Markov).
* Jeder Abfall von f erzwingt einen Zustandswechsel. Ein Abfall belegt ≥ 2 Schichten.

Entscheidend ist der **Exzess e := n − 2N**, also wie viele Schichten nach vollständiger Erschöpfung übrig bleiben.

**Satz E1 (verallgemeinertes Thm 6.3).** Angenommen NP ⊆ P/poly. Dann hat jede Ein-Ausgangs-NP-Familie mit d(f) ≤ N = 2^r − 1
Schaltungen mit r NOTs der Größe **n^{e+O(1)}**.

*Beweis.* Setze g = max(0, e−1), j_g(x) = max(0, ⌈(|x|+1−f(x)−g)/2⌉) und R = max(j_g − 1, d_x).
1. R ist monoton und wächst bei jedem Abfall strikt (d_x tut das immer; j_g, solange es nicht abgeschnitten wird).
2. Es gilt 0 ≤ R ≤ N, denn j_g ≤ ⌈(n+1−g)/2⌉ = N + 1 und d_x ≤ d(f) ≤ N.
3. Ein k-ter Abfall braucht Gewicht ≥ 2k − 1. Daraus folgt: Jedes Niveau liegt in ≤ e + 4 Schichten.
4. Wie in 1.3: Lemma 5.1 mit Breite e + O(1) und ein Fischer-Inverter auf den N inneren Schwellen mit ⌈log(N+1)⌉ = r NOTs. ∎

*Prüfung:* `excess_rank.py` testet Monotonie, strikte Zunahme, 0 ≤ R ≤ N, Monotonie von f auf den Niveaus und
Breite ≤ e + 4 für alle x ∈ {0,1}^n. Ergebnis: rund 7.000 gültige Zufallsinstanzen mit n ≤ 8 und e ∈ {1,…,6}, 0 Fehler (`excess_rank.log`).

**Satz E2 (verschärftes Thm 6.1).** Für jedes r mit e = n − 2(2^r − 1) gibt es eine explizite Ein-Ausgangs-NP-Familie
mit I(F) = r und L_{≤r}(F) ≥ 2^{Ω(√e'/log e')} mit e' = e − o(e). Für e = n^{Ω(1)} ist sie NP-vollständig.

*Konstruktion:* Blöcke X (|X| ≈ e − e^{1/2}), Y (Graph mit e^{1/2} Bits), Z (Rest, |Z| ≥ 2N = a + 1). Dann
F = Parität auf |x| ≤ a und HR(X) ∨ CLIQUE(Y) darüber.
* Teilwürfel Q = {Y = 0, Z = 1}: Q liegt oberhalb von a, weil |Z| > a; also F|_Q = HR(X) mit L_{≤0} ≥ 2^{Ω(√|X|/log|X|)} (CKR22).
* NP-Härte: X = 0, Y = Graph, Z = 1.

Kardeş durfte nur auf 1 fixieren, weil sie ein einziges Cliquenprädikat nutzt. Die Schicht-Reserve oberhalb von a erlaubt aber Nullen.

**Folgerung:** Bei n = 2^m − 1 und Fisch − 2 ist e = (n+3)/2. Das gibt **2^{Ω(√n/log n)} statt 2^{Ω̃(n^{1/4})}** für eine NP-vollständige Familie.
Allgemein gilt die exakte Übertragung: Bei Fisch − 2 ist die negationsbeschränkte Größe *gleich* der monotonen Größe einer
Θ(n)-Bit-Funktion. Ab dort hängt alles an der Quadratwurzel-Barriere der monotonen Schranken.

**Wo die Klippe exakt sitzt** (unbeschränkte NOTs, N = 2^r − 1):

| Bereich | Status |
|---|---|
| e ≤ O(1) | Unter NP ⊆ P/poly polynomiell (E1). Superpolynomielle Schranke ⇔ NP ⊄ P/poly-Typ (Kor. 6.4 verallgemeinert). |
| ω(1) ≤ e ≤ O(log n) | Offen. Die monotone Übertragung ist **tot**: Jede monotone Funktion auf ≤ e Bits hat Größe 2^{O(e)} = poly. Obere Schranke unter NP ⊆ P/poly nur n^{O(e)}. |
| O(log n) ≤ e ≤ O(log² n) | Offen. Ginge mit monotonen Schranken exp(m^{1/2+τ}); das ist genau Thompsons Quadratwurzel-Schwelle (§6). |
| e ≥ (log n)^{2+ε} | Unbedingt superpolynomiell (E2); NP-vollständig, falls e = n^{Ω(1)}. |

**Audit-Befund A1.** Thm 1.4(i) in der Einleitung sagt „for every sufficiently large n“. Thm 6.1 gilt nur für n = 2^m − 1, und sonst ist F_n ≡ 0, also I = 0 ≠ Fisch − 2.
Das lässt sich auch nicht reparieren: Für **n = 2^k** ist bei Fisch − 2 = k − 1 NOTs e = 2. Eine Aussage im Stil von Thm 6.1
bei diesen Längen würde nach E1 bereits NP ⊄ P/poly liefern.

**Die Marken Fisch − 2 / Fisch − 1 sind Rundungsartefakte.** Die wahre Klippe liegt bei 2^{r+1} ≈ n, also bei r ≈ log₂ n − 1 reell,
und ist nur bei n + 1 = 2^m deckungsgleich mit dem Schritt von Fisch − 2 zu Fisch − 1.

Damit beantwortet sich die Frage nach einer **echten Wand oder einem Spalt**:
* Zwischen Fisch − 2 und Fisch − 1 liegt eine echte Wand (e springt bei n = 2^m − 1 von (n+3)/2 auf 1).
* Der einzige „Spalt“ ist das Exzessband ω(1) ≤ e ≤ O(log² n). Bei unbeschränkten NOTs ist er nur über Längen nahe 2^k zugänglich.
* Es ist kein Natural-Proofs-Kollaps im Spiel: Es geht um reine Markov/Fischer-Kapazität plus die Grenzen der monotonen Methode.

**Satz E5 (Zwischenmodell NOT-Tiefe).** Die NOT-Gatter seien in k Ebenen der Größen ℓ₁, …, ℓ_k zerlegt (ein NOT der Ebene i
hängt nur von NOTs tieferer Ebenen ab). Dann ist die Kapazität **N ≤ ∏(ℓ_i + 1) − 1**, und das ist scharf.
* *Beweis:* Ebene-1-Ausgänge sind antiton und wechseln ≤ ℓ₁-mal. Innerhalb eines Segments mit konstanter Ebene 1 sind die Eingänge
  der Ebene 2 monoton in x, also wechselt Ebene 2 ≤ ℓ₂-mal pro Segment, und so weiter per Induktion.
* *Scharf:* Ein gemischt-radixer Unär-Zähler auf ⌈(|x|+1)/2⌉ (Ziffernschwellen monoton in x und in tieferen NOT-Ausgängen) realisiert alle Zustände.
* Unbeschränkt (ℓ_i = 1) ergibt 2^r, also Markov; bei Tiefe 1 ist es r.
* E2 überträgt sich wörtlich, weil Lemma 6.2(2) nur „≤ N Wechsel pro Kette“ braucht: Auf einem Teilwürfel über a ist z konstant.

**Beispiel:** n = 2^m − 1, **Fisch − 1 NOTs, aber NOT-Tiefe ≤ Fisch − 2**. Dann gilt
N ≤ 3·2^{m−3} − 1 und e ≈ n/4, und es folgt eine unbedingte Schranke 2^{Ω(√n/log n)} für eine explizite NP-vollständige
Funktion, die im Modell endlich berechenbar ist.

Das ist das verlangte „Zwischenmodell zwischen Fisch − 2 und Fisch − 1“. Es ist aber derselbe Mechanismus: Die letzte NOT-Ebene ist die Kapazitätsverdopplung.

Fan-out der NOT-Gatter ist **kein** Zwischenmodell, denn ein NOT mit Fan-out 1 vor einem ∧(z, z) mit beliebigem Fan-out ist äquivalent.
Neuheit von E5 habe ich nicht geprüft; die Aussage ist naheliegend und könnte bekannt sein.

## 2. (b) Angriffsspiel TR26-361 × Kardeş

### 2.1 Cruz' Reduktion (rekonstruiert, deckungsgleich mit Thompson Lemma 5)

D_b f = ⋁_{i ≤ b} f(x_i) auf disjunkten Blöcken, mit f(0) = 0 und b ≥ 2^q. Hat die Schaltung q NOTs und s Binärgatter,
dann gilt **MC(f) ≤ s + max(q−1, 0)**, und die Zahl der AND-Gatter steigt nicht.

*Beweis.* Behalte 2^q Blöcke, teile sie in Hälften A, B und schreibe F_A = ⋁_A f. Sei g der Eingang des ersten NOT (monoton).
* (i) Es gibt a mit F_A(a) = 0 und g(a, 0) = 1. Dann ist g(a, ·) ≡ 1, das NOT ist konstant, und es bleibt D über B mit q − 1 NOTs.
* (ii) Sonst gilt g(·, 0) ≤ F_A. Dann ist F_A = g(x, 0) ∨ H(x, 0, z := 1); das kostet ein OR.
* Für q = 1 ist H monoton in z, also entfällt das OR.

Jede Stufe halbiert die Blöcke und entfernt ein NOT. ∎

Vergleich mit Kardeş: Ein OR von 2^q Kopien ersetzt die Maj-Bäume mit 2^{q+1} − 1 Kopien. Das bringt **+1 NOT** in Thm 2.3/3.2
(also d = ⌊log(n/m)⌋ statt ⌊log(n/m+1)⌋ − 1) und eine genaue Buchhaltung der AND-Gatter (wichtig für Thompsons Thm 4 und 11).

### 2.2 Prüfpunkt 1: weniger als 2^q Kopien?

* **Für allgemeine f ist das methodisch scharf.** Thompson, Prop. 3: Jede Projektion von CLIQUE auf ≥ 2^q disjunkte harte Blöcke
  erzwingt L − q = Ω(log L + L/k). Die Zählung der Kantenpositionen pro Block macht die Kopienzahl selbst zum Engpass.
* Eine generische Verbesserung auf b < 2^q würde schon bei q = 1, b = 1 behaupten, dass **ein einziges NOT-Gatter einer monotonen
  Funktion keine Gatter spart** (MC(f) ≤ L_{≤1}(f) + O(1)). Das ist nach meinem Wissen offen; ein Beweis wäre ein eigenes Resultat zu
  „1 NOT vs. 0 NOT“ für monotone f, ohne Bezug zur Kopientechnik. Nicht weiter verfolgt.
* **Struktur hilft nur, indem sie Kopien „gratis“ macht, nicht indem sie weniger verlangt.** CLIQUE ist OR-selbstreduzierbar: Eine
  disjunkte Vereinigung ist eine monotone Projektion. Meine erste Variante (Knoten-disjunkte Kopien plus Błasiok–Meierhöfer-Saat,
  ergibt log W − (2+ε) log log W für HALF-CLIQUE, und an der AM05-Schwelle log m − O(√log m · log log m)) ist durch Thompson
  **vollständig überholt**:
  * Thompson teilt Knotenmengen über zwei affine Selektoren mit fast n² Instanzen und erhält q ≥ L − O_C(log L + L/k).
  * Kor. 2 an der AM05-Schwelle: (2 − ε) log n NOTs erzwingen Größe n^{Ω(εk)}.
  * Thm 4 (Zeilentest auf Polynomen plus induzierte Matchings): L − 2 log L − log log L − O(1) unter einer Schranke für die AND-Gatter.

### 2.3 Prüfpunkt 2: schärfere Schranke für P-Funktionen, GEN, Tardos, k-CLIQUE

* **P-Funktionen:**
  * Mit disjunkten Kopien ist der Verlust genau (1/α + o(1)) log log n, wobei α der beste monotone Exponent einer expliziten P-Funktion in Eingabebits ist.
  * Matching hat α = 1/4 (also 4 + ε). Tardos' Funktion hat α = 1/6 und ist schlechter. Mit Cruz' OR kommt nur +1 NOT hinzu.
  * Eine Verbesserung auf 2 + ε verlangt eine monotone P-Funktion mit exp(Ω̃(m^{1/2})). Ob die Lifting-Funktionen (GEN, Tseitin-artige)
    das liefern, habe ich hier nicht nachgeprüft; ich behaupte es nicht.
  * Untergrenze für *jede* Kopiemethode: Verlust ≥ (1 + o(1)) log log n, weil MC ≤ 2^m gilt.
* **k-CLIQUE:** gesättigt durch Thompson (siehe oben). Andrades hat ½ log n − log log n − O(1) für HALF-CLIQUE (Amano–Maruoka-Überdeckung
  plus Teleskopargument plus Rao); er erwähnt eine KI-gestützte, unveröffentlichte Schranke (2 − o(1)) log n. Kein Spielraum, den ich
  sehe, über die Quadratwurzel-Schwelle hinaus.
* **Neu und belastbar aus diesem Punkt ist nur E2:** 2^{Ω(√n/log n)} bei Fisch − 2 für eine NP-vollständige Funktion, statt 2^{Ω̃(n^{1/4})}.

### 2.4 Prüfpunkt 3: Lean

Folgende Bausteine sind kurz und rein kombinatorisch:
* Cruz' Lemma (Induktion über q, zwei Fälle),
* das Kapazitätslemma E5 (Induktion über die Ebenen),
* Lemma 6.2(2) und (3).

Aufwand: Es gibt kein Schaltungs-DAG-Modell mit NOT-Zählung in unserem Bestand (Determinantal/ hat nur arithmetische Formeln). Ein
DAG-Modell (Liste von Gattern in topologischer Ordnung, Auswertung, NOT-Zähler, Restriktion auf Konstanten) schätze ich auf etwa
300–500 Zeilen, plus etwa 200 pro Lemma. Machbar, aber nur sinnvoll, wenn E1/E2/E5 publiziert werden sollen; für den P ≠ NP-Ast bringt es nichts.

## 3. (c) Offene Probleme und Angriffspunkte

* **Kardeş:** Es gibt keinen eigenen Abschnitt mit offenen Problemen. Implizit offen sind:
  * die Lücke log n − (4+ε) log log n zu ⌈log n⌉ − c für monotone P-Funktionen,
  * „how close to Fisch(n)“: beantwortet durch Thm 6.3, verfeinert durch E1.
* **Thompson §6:**
  * (1) Quadratwurzel-Schwelle: Eine Verbesserung des Koeffizienten 2 verlangt eine monotone Schranke exp(m^{1/2+τ}) für eine Funktion auf
    ≤ m Variablen, die die Projektion zulässt.
  * (2) Er bemerkt ausdrücklich, dass Kardeş' Thm 5.2 die Konsequenz „HALF-CLIQUE superpolynomiell bei ⌈log N⌉ − c ⇒ NP ⊄ P/poly“ nicht trägt,
    weil der Verlust wächst.
  * (3) Die Dreiecks-Frage c_△(η) → 0?
* **Andrades §7:** Die schwierigen Terme sind die niedriger Ordnung, nicht die Konstante.
* **Cruz:** Der Text war nicht zugänglich.

Abgleich mit unseren Barrieren:
* **Thompson §6 (1)** ist eine rein monotone Frage über die Quadratwurzel-Barriere (Sonnenblumen/Approximationsmethode). Sie würde nur das
  Exzessband O(log n) ≤ e ≤ O(log² n) und die log log-Koeffizienten verschieben, nichts an e = O(1). Kein Hebel gegen S1–S65.
* **c_△(η):** Ein Ergebnis über negationsbeschränkte Dreieckserkennung. Es berührt weder Schranken für unbeschränkte Schaltungen noch unsere
  algebraischen Äste (sdc/dc, Determinantal/).
* **Die einzige echte Brücke zu P ≠ NP** ist E1 / Kor. 6.4: Bei e = O(1) ist eine superpolynomielle Schranke äquivalent zu NP ⊄ P/poly.
  Das ist eine Äquivalenz, keine Reduktion auf etwas Leichteres; die Klippe überträgt keine Härte.
* Bezug zu S65 (Zählwand) und S64: keiner. Die Kopien-/Erschöpfungstechnik funktioniert nur, wo monotone Methoden greifen, und ist
  gegen Natural Proofs unauffällig, gerade weil sie nichts Nicht-Monotones beweist.

## 4. Barriere S66 — „Kapazitäts-/Exzesswand“

**(a) Mechanismus.** Alle bekannten negationsbeschränkten Untergrenzen (Kardeş, Cruz, Thompson, Andrades, AM05, TN96/ST02) sind von der Form:
* *Kapazitätserschöpfung* (Markov-Lex-Argument oder Halbierung der Kopien pro NOT) plus
* *monotoner Transfer* (Restriktion, unter der alle NOT-Ausgänge konstant werden).

Sie beweisen nie etwas jenseits einer monotonen Schranke für eine Teilfunktion.

**(b) Klippe.** Mit Exzess e = n − 2N gilt:
* e = O(1) ⇒ unter NP ⊆ P/poly polynomiell (E1). Superpolynomiell an dieser Stelle ist äquivalent zu NP ⊄ P/poly.
* e ≥ (log n)^{2+ε} ⇒ unbedingt (E2).
* Fisch − 1/Fisch − 2 ist ein Rundungsartefakt (A1).

**(c) Band.** ω(1) ≤ e ≤ O(log n) ist für jede Transfermethode unerreichbar (monotone Komplexität ≤ 2^e). Bei O(log n) ≤ e ≤ O(log² n)
braucht man monotone Exponenten > 1/2.

**(d) Kopien.** 2^q Kopien sind methodisch scharf (Thompson Prop. 3; b < 2^q generisch wäre ein 1-NOT-Resultat für monotone Funktionen).
Struktur (Selbstreduzierbarkeit, Packen) senkt nur den *Preis* der Kopien, nicht ihre Zahl.

## 5. Gate

* **GO(i), formal erfüllt:** E2 (2^{Ω(√n/log n)} bei Fisch − 2, NP-vollständig) und der +1-NOT-Gewinn durch Cruz statt Maj.
* **GO(ii), formal erfüllt:** E5 (Fisch − 1 NOTs bei NOT-Tiefe ≤ Fisch − 2: exponentiell) als Zwischenmodell.
* **Aber** das PRUNE-Kriterium des Auftrags trifft den Kern exakt:
  * Die Klippe klebt an der Markov/Fischer-Kapazität. E1 zeigt das präzise, sogar längengenau.
  * TR26-361 ist für 2^q Kopien methodisch scharf.
  * Alle GO-Treffer sind Erschöpfungsargumente plus monotone Schranken und enden an derselben Wand.

**Verdikt: PRUNE**, Barriere S66 dokumentiert. Die Nebenergebnisse E1, E2, E5 und A1 sind als kleine Notiz publizierbar (gegebenenfalls mit
Lean-Kern laut §2.4), für den P ≠ NP-Ast aber ohne Hebel.

Dateien: `excess_rank.py`, `excess_rank.log` (Prüfung von E1).
