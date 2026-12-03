import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B051
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR00LL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR00LRL : Box := [(56593902016227524,58951981266903670),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨8575970425635584,[6, 0, 9, 7, 2, 10, 3]⟩,.terminal⟩,⟨⟨18576091359958784,[6, 0, 9, 7, 2, 10, 1]⟩,.terminal⟩,⟨⟨6391557318114560,[1, 6, 12, 0, 9, 2, 10, 3]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨38513974934219008,[9, 2, 10, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 0 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨8575970425635584,[6, 0, 9, 7, 2, 10, 3]⟩,.terminal⟩,⟨⟨18576091359958784,[6, 0, 9, 7, 2, 10, 1]⟩,.terminal⟩,⟨⟨6391557318114560,[1, 6, 12, 0, 9, 2, 10, 3]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨38513974934219008,[9, 2, 10, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (369,1935,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR01L : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR01LL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR01LLL : Box := [(56593902016227524,58951981266903670),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨8575970425635584,[6, 0, 9, 7, 2, 10, 3]⟩,.terminal⟩,⟨⟨18576091359958784,[6, 0, 9, 7, 2, 10, 1]⟩,.terminal⟩,⟨⟨6391557318114560,[1, 6, 12, 0, 9, 2, 10, 3]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨38513974934219008,[9, 2, 10, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 0 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨8575970425635584,[6, 0, 9, 7, 2, 10, 3]⟩,.terminal⟩,⟨⟨18576091359958784,[6, 0, 9, 7, 2, 10, 1]⟩,.terminal⟩,⟨⟨6391557318114560,[1, 6, 12, 0, 9, 2, 10, 3]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨38513974934219008,[9, 2, 10, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (369,1935,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR02L : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR02RL : Box := [(56593902016227524,58951981266903670),(208690013684838987,209574293403842542),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(58951981266903670,61310060517579817),(208690013684838987,209574293403842542),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨14755981192810496,[9, 2, 10, 3, 6, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5009588100623616,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨10327543836023040,[9, 2, 10, 1, 6, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨41964480908470784,[9, 2, 10, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (369,1950,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,61310060517579817),(209574293403842542,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR03L : Box := [(56593902016227524,61310060517579817),(209574293403842542,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(56593902016227524,61310060517579817),(209574293403842542,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR03RL : Box := [(56593902016227524,58951981266903670),(209574293403842542,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(58951981266903670,61310060517579817),(209574293403842542,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨11321686291603712,[9, 2, 10, 3, 6, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5721923496127744,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨41935705953179392,[9, 2, 10, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11052202996120064,[10, 1, 6, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2026075300897024,[10, 3, 6, 12, 0, 9, 7, 2]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 0 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (369,1952,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,61310060517579817),(209574293403842542,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR04L : Box := [(56593902016227524,61310060517579817),(209574293403842542,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR04LL : Box := [(56593902016227524,58951981266903670),(209574293403842542,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(58951981266903670,61310060517579817),(209574293403842542,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨11321686291603712,[9, 2, 10, 3, 6, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5721923496127744,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨41935705953179392,[9, 2, 10, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11052202996120064,[10, 1, 6, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2026075300897024,[10, 3, 6, 12, 0, 9, 7, 2]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 0 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,61310060517579817),(209574293403842542,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (369,1952,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR05L : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR05LL : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR05LRL : Box := [(56593902016227524,58951981266903670),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(58951981266903670,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

theorem exactR05LRR : native3View.lookup (369,1954,0,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1954,0,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 0 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 6]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (369,1954,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR06LL : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR06LRL : Box := [(61310060517579817,63668139768255964),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

theorem exactR06LRL : native3View.lookup (369,1954,1,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1954,1,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(63668139768255964,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 0 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 6]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (369,1954,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR07L : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) .done .done) .done)

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,1954,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,63668139768255964),(208690013684838987,209574293403842542),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,3739583090885507),(-2421810699618486,-2152720621883098)]

def boxR08L : Box := [(61310060517579817,63668139768255964),(208690013684838987,209574293403842542),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,3739583090885507),(-2421810699618486,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 11, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,63668139768255964),(208690013684838987,209574293403842542),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,3739583090885507),(-2421810699618486,-2152720621883098)]

def boxR08RL : Box := [(61310060517579817,62489100142917890),(208690013684838987,209574293403842542),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,3739583090885507),(-2421810699618486,-2152720621883098)]

def boxR08RLL : Box := [(61310060517579817,62489100142917890),(208690013684838987,209574293403842542),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,3739583090885507),(-2421810699618486,-2152720621883098)]

theorem exactR08RLL : native3View.lookup (369,1960,0,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1960,0,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(61310060517579817,62489100142917890),(208690013684838987,209574293403842542),(5305678314021330,6189958033024885),(16658142859399078,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,3739583090885507),(-2421810699618486,-2152720621883098)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨40152033320245248,[6, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨31905560717682688,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 3 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(62489100142917890,63668139768255964),(208690013684838987,209574293403842542),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,3739583090885507),(-2421810699618486,-2152720621883098)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨40152033320245248,[6, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨31905560717682688,[0, 2, 10, 3, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 0 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (369,1960,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,63668139768255964),(209574293403842542,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,3739583090885507),(-2421810699618486,-2152720621883098)]

def boxR09L : Box := [(61310060517579817,63668139768255964),(209574293403842542,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,3739583090885507),(-2421810699618486,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 11, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,63668139768255964),(209574293403842542,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,3739583090885507),(-2421810699618486,-2152720621883098)]

def boxR09RL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,3739583090885507),(-2421810699618486,-2152720621883098)]

def boxR09RLL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,3739583090885507),(-2421810699618486,-2152720621883098)]

theorem exactR09RLL : native3View.lookup (369,1969,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1969,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210458573122846097),(5305678314021330,6189958033024885),(16658142859399078,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,3739583090885507),(-2421810699618486,-2152720621883098)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨34214907040097792,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨4366567066305792,[10, 1, 3, 6, 12, 0, 9, 7, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11405455364898304,[6, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨22070664566626048,[10, 1, 11, 6, 12, 0, 9, 7, 2]⟩,.terminal⟩] (.branch (1,1) (.branch (2,0) (.branch (1,0) .done (.branch (2,1) .done (.branch (0,0) (.branch (1,3) .done (.branch (0,3) .done .done)) .done))) .done) .done)

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 3 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,3739583090885507),(-2421810699618486,-2152720621883098)]

def boxR09RRL : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,3739583090885507),(-2421810699618486,-2152720621883098)]

theorem exactR09RRL : native3View.lookup (369,1969,1,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1969,1,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(5305678314021330,6189958033024885),(16658142859399078,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,3739583090885507),(-2421810699618486,-2152720621883098)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨34214907040097792,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨4366567066305792,[10, 1, 3, 6, 12, 0, 9, 7, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11405455364898304,[6, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨22070664566626048,[10, 1, 11, 6, 12, 0, 9, 7, 2]⟩,.terminal⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 3 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 0 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (369,1969,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR10L : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR10LL : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 3, 1, 11, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,1975,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR11LL : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 11, 6]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR11LRL : Box := [(61310060517579817,63668139768255964),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

theorem exactR11LRL : native3View.lookup (369,1975,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1975,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(63668139768255964,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 0 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 4 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR11RL : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 6]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 6]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 4 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,1975,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,63668139768255964),(208690013684838987,209574293403842542),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(7479166181771014,7819128280942424),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2421810699618486,-2152720621883098)]

def boxR12L : Box := [(61310060517579817,63668139768255964),(208690013684838987,209574293403842542),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(7479166181771014,7819128280942424),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2421810699618486,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 11, 6]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,63668139768255964),(208690013684838987,209574293403842542),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,7819128280942424),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2421810699618486,-2152720621883098)]

def boxR12RL : Box := [(61310060517579817,62489100142917890),(208690013684838987,209574293403842542),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,7819128280942424),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2421810699618486,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 3, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(62489100142917890,63668139768255964),(208690013684838987,209574293403842542),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,7819128280942424),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2421810699618486,-2152720621883098)]

def boxR12RRL : Box := [(62489100142917890,63668139768255964),(208690013684838987,209574293403842542),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,7819128280942424),(-8610882487532389,-8072702332061615),(3399620991714097,3739583090885507),(-2421810699618486,-2152720621883098)]

theorem exactR12RRL : native3View.lookup (369,1984,0,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1984,0,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(62489100142917890,63668139768255964),(208690013684838987,209574293403842542),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,7819128280942424),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2421810699618486,-2152720621883098)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨36921738674632448,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨25410183702753536,[6, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨9725671660541952,[10, 1, 6, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 0 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,1984,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR13L : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR13LL : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR13LRL : Box := [(56593902016227524,58951981266903670),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(58951981266903670,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 3, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] (.branch (0,1) .done .done)

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 0 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 4 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR13RL : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(56593902016227524,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 4, 6]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 4 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (369,1991,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR14LL : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 11, 6]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR14LRL : Box := [(61310060517579817,63668139768255964),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

theorem exactR14LRL : native3View.lookup (369,1991,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1991,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(63668139768255964,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 0 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 4 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR14RL : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 6]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR14RRL : Box := [(61310060517579817,63668139768255964),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

theorem exactR14RRL : native3View.lookup (369,1991,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1991,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(63668139768255964,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 6]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 0 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 4 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (369,1991,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨18707845723535616,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨16193775858106112,[6, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12016428555674880,[10, 1, 3, 6, 12, 0, 9, 2, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨20264584155310080,[10, 3, 6, 12, 0, 9, 7, 2]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨4874959745301248,[10, 1, 3, 4, 0, 9, 2, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR15RL : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR15RLL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨18707845723535616,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨16193775858106112,[6, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12016428555674880,[10, 1, 3, 6, 12, 0, 9, 2, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨20264584155310080,[10, 3, 6, 12, 0, 9, 7, 2]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨4874959745301248,[10, 1, 3, 4, 0, 9, 2, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (369,2065,0,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2065,0,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 0 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 4 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (369,2065,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B051
