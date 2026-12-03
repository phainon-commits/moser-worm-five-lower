import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (2,3) .done (.branch (0,0) .done (.branch (0,1) (.branch (1,0) .done .done) .done))))

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (369,499,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR01L : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR01RL : Box := [(56593902016227524,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR01RRL : Box := [(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR01RRL : native3View.lookup (369,499,0,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,499,0,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(58951981266903670,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR01RRR : native3View.lookup (369,499,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,499,1,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (369,499,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 12]⟩,.terminal⟩] (.branch (0,1) .done (.branch (0,0) .done (.branch (2,3) .done (.branch (0,3) .done .done))))

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR02RL : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR02RLL : Box := [(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR02RLL : native3View.lookup (369,499,2,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,499,2,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 1 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR02RRL : Box := [(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR02RRL : native3View.lookup (369,499,3,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,499,3,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 1 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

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

theorem source_R02 : hybridView.lookup (369,499,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR03LL : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 0 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR03RL : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR03RLL : Box := [(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR03RLL : native3View.lookup (369,499,4,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,499,4,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR03RLR : native3View.lookup (369,499,5,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,499,5,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR03RRL : Box := [(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR03RRL : native3View.lookup (369,499,6,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,499,6,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR03RRR : native3View.lookup (369,499,7,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,499,7,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 1 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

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

theorem source_R03 : hybridView.lookup (369,499,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR04LL : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR04LRL : Box := [(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR04LRL : native3View.lookup (369,499,8,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,499,8,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 1 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 0 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (369,499,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR05LL : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR05LLL : Box := [(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR05LLL : native3View.lookup (369,499,9,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,499,9,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 1 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR05LRL : Box := [(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR05LRL : native3View.lookup (369,499,10,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,499,10,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR05LRR : native3View.lookup (369,499,11,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,499,11,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 1 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 0 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (369,499,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,4421398595017775),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,4421398595017775),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨23685212863593472,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨19699318712570624,[12, 0, 7, 8, 10, 1, 3, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11631031562235136,[12, 0, 9, 2, 8, 10, 1, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6021816700782080,[6, 12, 0, 2, 8, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5735075881259008,[6, 12, 0, 7, 8, 10, 1]⟩,.terminal⟩,⟨⟨5285138317487616,[4, 12, 0, 9, 2, 8, 10, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,4421398595017775),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR06RL : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,4421398595017775),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1614540466412324)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,4421398595017775),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR06RRL : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,4421398595017775),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨23685212863593472,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨19699318712570624,[12, 0, 7, 8, 10, 1, 3, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11631031562235136,[12, 0, 9, 2, 8, 10, 1, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6021816700782080,[6, 12, 0, 2, 8, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5735075881259008,[6, 12, 0, 7, 8, 10, 1]⟩,.terminal⟩,⟨⟨5285138317487616,[4, 12, 0, 9, 2, 8, 10, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,0) .done (.branch (1,3) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,3) .done .done))) .done)))

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,4421398595017775),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 4 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (369,501,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR07L : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1614540466412324)]

def boxR07LL : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1614540466412324)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1614540466412324)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (2,0) .done (.branch (1,0) (.branch (0,0) .done .done) .done)))

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR07RL : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR07RRL : Box := [(56593902016227524,58951981266903670),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR07RRR : native3View.lookup (369,502,0,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,502,0,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 0 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 4 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,502,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1614540466412324)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR08RL : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR08RRL : Box := [(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR08RRL : native3View.lookup (369,502,1,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,502,1,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR08RRR : native3View.lookup (369,502,2,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,502,2,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 0 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (369,502,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1614540466412324)]

def boxR09LL : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1614540466412324)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1614540466412324)]

def boxR09LRL : Box := [(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1614540466412324)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1614540466412324)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 6, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 0 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 4 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR09RL : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR09RRL : Box := [(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR09RRL : native3View.lookup (369,502,3,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,502,3,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR09RRR : native3View.lookup (369,502,4,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,502,4,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 0 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 4 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (369,502,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR10L : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1614540466412324)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR10RL : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 4 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,502,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1614540466412324)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR11RL : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR11RLL : Box := [(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR11RLL : native3View.lookup (369,502,6,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,502,6,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR11RLR : native3View.lookup (369,502,7,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,502,7,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 0 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,502,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1614540466412324)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR12RL : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR12RLL : Box := [(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR12RLL : native3View.lookup (369,502,8,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,502,8,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,0) .done .done) .done)

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 0 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 4 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,502,6,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR13L : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 6, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR13RL : Box := [(56593902016227524,58951981266903670),(208690013684838987,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR13RRL : Box := [(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR13RRL : native3View.lookup (369,504,0,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,504,0,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(58951981266903670,61310060517579817),(210458573122846097,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨27007967407849216,[12, 0, 9, 7, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16912006950005760,[6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨576582825212672,[1, 4, 12, 0, 9, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨938433667698176,[12, 0, 7, 2, 8, 1, 11, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4859069880207104,[4, 12, 0, 9, 2, 8, 10, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10202673974674176,[12, 0, 9, 2, 8, 10, 3, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11560859332280832,[3, 6, 12, 0, 9, 7, 8, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 1 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 0 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (369,504,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR14LL : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR14LLL : Box := [(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR14LLL : native3View.lookup (369,504,1,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,504,1,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨27007967407849216,[12, 0, 9, 7, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16912006950005760,[6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨576582825212672,[1, 4, 12, 0, 9, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨938433667698176,[12, 0, 7, 2, 8, 1, 11, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4859069880207104,[4, 12, 0, 9, 2, 8, 10, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10202673974674176,[12, 0, 9, 2, 8, 10, 3, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11560859332280832,[3, 6, 12, 0, 9, 7, 8, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,0) .done (.branch (1,1) .done (.branch (1,0) .done .done)))

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 1 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR14LRL : Box := [(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨27007967407849216,[12, 0, 9, 7, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16912006950005760,[6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨576582825212672,[1, 4, 12, 0, 9, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨938433667698176,[12, 0, 7, 2, 8, 1, 11, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4859069880207104,[4, 12, 0, 9, 2, 8, 10, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10202673974674176,[12, 0, 9, 2, 8, 10, 3, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11560859332280832,[3, 6, 12, 0, 9, 7, 8, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,0) .done (.branch (1,1) .done (.branch (1,3) (.branch (1,0) .done .done) .done)))

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 1 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 0 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR14RL : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR14RLL : Box := [(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR14RLL : native3View.lookup (369,504,2,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,504,2,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨27007967407849216,[12, 0, 9, 7, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16912006950005760,[6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨576582825212672,[1, 4, 12, 0, 9, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨938433667698176,[12, 0, 7, 2, 8, 1, 11, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4859069880207104,[4, 12, 0, 9, 2, 8, 10, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10202673974674176,[12, 0, 9, 2, 8, 10, 3, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11560859332280832,[3, 6, 12, 0, 9, 7, 8, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 1 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR14RRL : Box := [(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR14RRL : native3View.lookup (369,504,3,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,504,3,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨27007967407849216,[12, 0, 9, 7, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16912006950005760,[6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨576582825212672,[1, 4, 12, 0, 9, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨938433667698176,[12, 0, 7, 2, 8, 1, 11, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4859069880207104,[4, 12, 0, 9, 2, 8, 10, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10202673974674176,[12, 0, 9, 2, 8, 10, 3, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11560859332280832,[3, 6, 12, 0, 9, 7, 8, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,0) .done (.branch (1,1) .done (.branch (1,3) .done .done)))

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 1 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 0 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (369,504,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR15LL : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR15LLL : Box := [(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR15LLL : native3View.lookup (369,504,4,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,504,4,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨27007967407849216,[12, 0, 9, 7, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16912006950005760,[6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨576582825212672,[1, 4, 12, 0, 9, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨938433667698176,[12, 0, 7, 2, 8, 1, 11, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4859069880207104,[4, 12, 0, 9, 2, 8, 10, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10202673974674176,[12, 0, 9, 2, 8, 10, 3, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11560859332280832,[3, 6, 12, 0, 9, 7, 8, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 1 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR15LRL : Box := [(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR15LRL : native3View.lookup (369,504,5,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,504,5,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨27007967407849216,[12, 0, 9, 7, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16912006950005760,[6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨576582825212672,[1, 4, 12, 0, 9, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨938433667698176,[12, 0, 7, 2, 8, 1, 11, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4859069880207104,[4, 12, 0, 9, 2, 8, 10, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10202673974674176,[12, 0, 9, 2, 8, 10, 3, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11560859332280832,[3, 6, 12, 0, 9, 7, 8, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,0) .done (.branch (1,1) .done (.branch (1,3) (.branch (1,0) .done .done) .done)))

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 1 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 0 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (369,504,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B013
