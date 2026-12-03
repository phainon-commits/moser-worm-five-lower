import Dec03.EfficientHigh
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
inductive ProofTree where
  | leaf (rule : FullHigh.Rule)
  | split (axis : Nat) (l r : ProofTree)

def accepted : ProofTree → Box → Bool
  | .leaf r,b => EfficientHigh.check r b
  | .split a l r,b =>
    let children := closedChildren b a
    accepted l children.1 && accepted r children.2

def Excludes (b : Box) : Prop :=
  ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), inBox nativeReal (nativeCoord p) 0 b → U4 < normArea5 p w

theorem join {a : Nat} {b l r : Box} (equation : closedChildren b a = (l,r))
    (left : Excludes l) (right : Excludes r) : Excludes b := by
  intro p w h
  have both := closedChildren_cover (nativeCoord p) b a h
  rw [equation] at both
  exact both.elim (left p w) (right p w)

theorem sound (t : ProofTree) (b : Box) (ok : accepted t b = true) : Excludes b := by
  induction t generalizing b with
  | leaf r =>
    intro p w h
    have check : EfficientHigh.check r b = true := ok
    rw [EfficientHigh.check_eq] at check
    exact FullHigh.rule_strict r b p w check h
  | split axis l r left right =>
    have pair : (accepted l (closedChildren b axis).1 && accepted r (closedChildren b axis).2) = true := ok
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp pair
    exact join rfl (left _ hl) (right _ hr)

def rule1 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def rule2 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def rule3 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7]⟩,(.rotate 4 .terminal)⟩] .done
def rule4 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def rule5 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] ((.branch (1,3) (.branch (1,1) .done .done) .done))
def rule6 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done
def rule7 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def rule8 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] ((.branch (1,3) .done .done))
def rule9 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] ((.branch (1,3) (.branch (1,1) (.branch (2,1) .done (.branch (1,0) .done .done)) .done) .done))
def rule10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7]⟩,.terminal⟩] ((.branch (1,1) .done .done))
def rule11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def rule12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] ((.branch (1,3) (.branch (1,0) .done .done) .done))
def rule13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7]⟩,.terminal⟩] .done
def rule14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] ((.branch (2,1) .done (.branch (1,1) (.branch (1,3) (.branch (2,3) .done .done) .done) .done)))
def rule15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] ((.branch (1,1) .done .done))
def rule16 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 6, 7]⟩,.terminal⟩] .done
def rule17 : FullHigh.Rule := .corner [⟨⟨67251386639435008,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨4806207398492928,[9, 2, 10, 1, 4, 12]⟩,.terminal⟩] .done
def rule18 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 7]⟩,(.cut 4 7 true (.side 6 true) .terminal (.cut 0 4 true (.side 9 true) .terminal .terminal))⟩] .done
def rule19 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] ((.branch (1,1) .done (.branch (1,0) .done .done)))
def rule20 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done
def rule21 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done
def rule22 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 7]⟩,(.cut 4 7 true (.side 6 true) .terminal (.cut 0 4 true (.side 9 true) .terminal .terminal))⟩] ((.branch (1,1) .done .done))
def rule23 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] ((.branch (1,1) .done .done))
def rule24 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] ((.branch (1,1) (.branch (2,1) .done .done) .done))
def rule25 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 10, 1, 6, 4, 12]⟩,(.cut 3 6 true (.side 6 true) .terminal .terminal)⟩] .done
def rule26 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 6, 7]⟩,(.rotate 5 .terminal)⟩] .done
def rule27 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def rule28 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7]⟩,.terminal⟩] .done
def rule29 : FullHigh.Rule := .corner [⟨⟨66984269882194688,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨5073324155733248,[9, 2, 10, 1, 4, 12]⟩,.terminal⟩] .done
def rule30 : FullHigh.Rule := .corner [⟨⟨27226684604987648,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨44830909432940288,[4, 12, 9, 2, 3, 10, 1]⟩,.terminal⟩] .done
def rule31 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 6, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] ((.branch (1,0) .done (.branch (0,3) .done (.branch (1,3) .done .done))))
def rule32 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def rule33 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] ((.branch (1,0) .done .done))
def rule34 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done
def rule35 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 6, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] ((.branch (1,0) .done (.branch (1,3) .done .done)))
def rule36 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 6, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] ((.branch (1,0) .done (.branch (2,1) .done (.branch (0,1) (.branch (1,1) .done .done) .done))))
def rule37 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 6, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] ((.branch (1,0) .done (.branch (1,3) .done .done)))
def rule38 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def rule39 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] ((.branch (1,1) .done .done))
def rule40 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7]⟩,.terminal⟩] .done
def rule41 : FullHigh.Rule := .corner [⟨⟨3463722323149056,[9, 2, 10, 1, 6, 7]⟩,.terminal⟩,⟨⟨68593871714778880,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩] ((.branch (0,3) (.branch (1,1) (.branch (2,3) .done (.branch (2,0) .done .done)) .done) .done))
def rule42 : FullHigh.Rule := .corner [⟨⟨69292729465033472,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨1813179253089792,[9, 10, 1, 4, 7]⟩,.terminal⟩,⟨⟨951685319804672,[9, 8, 1, 4, 7]⟩,.terminal⟩] ((.branch (0,3) (.branch (2,3) .done (.branch (1,0) .done (.branch (2,0) .done (.branch (0,1) (.branch (0,0) .done .done) .done)))) .done))
def rule43 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 10, 1, 6, 4, 12]⟩,(.cut 3 6 true (.side 6 true) .terminal .terminal)⟩] ((.branch (1,0) (.branch (1,3) (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) (.branch (1,1) .done .done) .done))) .done) .done))
def rule44 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def rule45 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] ((.branch (1,1) .done .done))
def rule46 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 10, 1, 6, 4, 12]⟩,(.cut 3 6 true (.side 6 true) .terminal .terminal)⟩] ((.branch (1,0) (.branch (1,3) (.branch (2,1) .done (.branch (2,3) .done (.branch (1,1) .done .done))) .done) .done))
def rule47 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def rule48 : FullHigh.Rule := .corner [⟨⟨69222710043282944,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨1806707635858688,[9, 10, 1, 4, 7]⟩,.terminal⟩,⟨⟨1028176358786304,[9, 8, 1, 4, 7]⟩,.terminal⟩] ((.branch (0,3) (.branch (2,3) .done (.branch (1,0) .done .done)) .done))
def rule49 : FullHigh.Rule := .corner [⟨⟨69149052030706176,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨1799899718119936,[9, 10, 1, 4, 7]⟩,.terminal⟩,⟨⟨1108642289101824,[9, 8, 1, 4, 7]⟩,.terminal⟩] .done
def rule50 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 12]⟩,.terminal⟩] .done
def rule51 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done
def rule52 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] .done
def rule53 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] ((.branch (1,1) .done (.branch (1,3) (.branch (0,1) .done .done) .done)))
def rule54 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] ((.branch (1,1) (.branch (2,1) .done (.branch (2,3) .done .done)) .done))
def rule55 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done
def rule56 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 12]⟩,.terminal⟩] ((.branch (1,0) (.branch (1,1) .done (.branch (1,3) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)) .done))
def rule57 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] .done
def rule58 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done
def rule59 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] ((.branch (1,1) .done .done))
def rule60 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] ((.branch (1,0) .done .done))
def rule61 : FullHigh.Rule := .corner [⟨⟨69071464239942400,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨1792728586581504,[9, 10, 1, 4, 7]⟩,.terminal⟩,⟨⟨1193401211404032,[9, 8, 1, 4, 7]⟩,.terminal⟩] .done
def rule62 : FullHigh.Rule := .corner [⟨⟨3463722323149056,[9, 2, 10, 1, 6, 7]⟩,.terminal⟩,⟨⟨68593871714778880,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩] ((.branch (0,3) (.branch (1,1) (.branch (2,3) .done (.branch (2,0) .done (.branch (1,0) .done .done))) .done) .done))
def rule63 : FullHigh.Rule := .corner [⟨⟨68989623561413632,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨1785164377507328,[9, 10, 1, 4, 7]⟩,.terminal⟩,⟨⟨1282806099006976,[9, 8, 1, 4, 7]⟩,.terminal⟩] .done
def rule64 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 6, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] ((.branch (1,1) .done .done))
def rule65 : FullHigh.Rule := .corner [⟨⟨68903170465603584,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨1777173861011456,[9, 10, 1, 4, 7]⟩,.terminal⟩,⟨⟨1377249711312896,[9, 8, 1, 4, 7]⟩,.terminal⟩] .done
def rule66 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 6, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def rule67 : FullHigh.Rule := .corner [⟨⟨68811703722834176,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨1768719953027328,[9, 10, 1, 4, 7]⟩,.terminal⟩,⟨⟨1477170362066432,[9, 8, 1, 4, 7]⟩,.terminal⟩] .done
def rule68 : FullHigh.Rule := .corner [⟨⟨6191712931906560,[9, 8, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨65865881106021376,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩] ((.branch (1,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done)))
def rule69 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] ((.branch (1,1) (.branch (2,1) .done (.branch (1,3) .done .done)) .done))
def rule70 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] ((.branch (1,1) .done .done))
def rule71 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] ((.branch (2,1) .done .done))
def rule72 : FullHigh.Rule := .corner [⟨⟨53777840180811776,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨18279753857116160,[9, 8, 1, 4, 7]⟩,.terminal⟩] .done
def rule73 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def rule74 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] ((.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done)))
def rule75 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def rule76 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 3 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] ((.branch (1,1) .done .done))
def rule77 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 3 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done
def rule78 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 6, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def rule79 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def rule80 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] ((.branch (1,0) .done (.branch (1,1) .done (.branch (0,3) .done .done))))
def rule81 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] ((.branch (1,1) .done (.branch (1,0) .done (.branch (2,1) .done .done))))
def rule82 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 6, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def rule83 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 7]⟩,.terminal⟩] .done
def rule84 : FullHigh.Rule := .corner [⟨⟨53777840180811776,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨18279753857116160,[9, 8, 1, 4, 7]⟩,.terminal⟩] ((.branch (1,1) .done (.branch (0,1) .done .done)))
def rule85 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def rule86 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 6, 7]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] ((.branch (1,0) .done (.branch (1,1) .done .done)))
def rule87 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] ((.branch (1,0) .done (.branch (1,1) .done (.branch (2,1) .done .done))))
def rule88 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def rule89 : FullHigh.Rule := .corner [⟨⟨39752237173908992,[10, 1, 4, 7, 12, 9, 2]⟩,.terminal⟩,⟨⟨32305356864018944,[2, 10, 1, 6, 4, 12, 9]⟩,.terminal⟩] .done
def rule90 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12]⟩,.terminal⟩] .done
def rule91 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done
def rule92 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 1 5 true (.side 9 true) .terminal .terminal))⟩] .done
def rule93 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] ((.branch (1,1) (.branch (1,0) .done .done) .done))
def rule94 : FullHigh.Rule := .corner [⟨⟨4065041090948096,[6, 7, 12, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨67992552946979840,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩] .done
def rule95 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def rule96 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done
def rule97 : FullHigh.Rule := .corner [⟨⟨68776663806760960,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨3280930231166976,[2, 10, 1, 4, 7, 9]⟩,.terminal⟩] .done
def rule98 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] ((.branch (1,1) .done (.branch (1,0) .done .done)))
def rule99 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def rule100 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def rule101 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done
def rule102 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 12]⟩,.terminal⟩] .done
def rule103 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done
def rule104 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def rule105 : FullHigh.Rule := .corner [⟨⟨3280930231166976,[9, 8, 10, 1, 4, 7]⟩,.terminal⟩,⟨⟨68776663806760960,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩] .done
def rule106 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 12]⟩,.terminal⟩] .done
def rule107 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done
def rule108 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def rule109 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done
def rule110 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] ((.branch (1,1) .done (.branch (1,0) .done .done)))
def rule111 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def rule112 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 4]⟩,.terminal⟩] .done
def rule113 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def rule114 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done
def rule115 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] ((.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done (.branch (2,1) .done .done)) .done)))
def rule116 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done
def rule117 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 3, 10, 1, 4, 7, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩] .done
def rule118 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7]⟩,.terminal⟩] ((.branch (1,1) (.branch (1,0) .done .done) .done))
def rule119 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 6, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done
def rule120 : FullHigh.Rule := .corner [⟨⟨1889746199684096,[2, 10, 1, 6, 7, 12, 9]⟩,.terminal⟩,⟨⟨66999754580166144,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨3168093258077696,[9, 2, 10, 1, 6, 12]⟩,.terminal⟩] ((.branch (1,1) (.branch (0,3) (.branch (2,3) .done .done) .done) .done))
def rule121 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def rule122 : FullHigh.Rule := .corner [⟨⟨5568115366475520,[9, 8, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨66489478671452416,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩] ((.branch (1,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done)))
def rule123 : FullHigh.Rule := .corner [⟨⟨1889746199684096,[2, 10, 1, 6, 7, 12, 9]⟩,.terminal⟩,⟨⟨66999754580166144,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨3168093258077696,[9, 2, 10, 1, 6, 12]⟩,.terminal⟩] ((.branch (1,1) (.branch (0,3) (.branch (2,3) .done (.branch (0,1) .done (.branch (2,0) .done (.branch (1,0) .done .done)))) .done) .done))
def rule124 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7, 12]⟩,(.rotate 1 .terminal)⟩] ((.branch (1,1) (.branch (1,3) .done (.branch (2,1) .done .done)) .done))
def rule125 : FullHigh.Rule := .corner [⟨⟨1889746199684096,[2, 10, 1, 6, 7, 12, 9]⟩,.terminal⟩,⟨⟨66999754580166144,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨3168093258077696,[9, 2, 10, 1, 6, 12]⟩,.terminal⟩] .done
def rule126 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def rule127 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done
def rule128 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 12]⟩,.terminal⟩] .done
end FifthStrict.ClosedNative270a17854
