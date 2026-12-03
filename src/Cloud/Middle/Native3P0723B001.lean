import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0723B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(311266461089251372,314803579965265592),(198078657056796327,226375608064910089),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,0),(0,10878787173485113),(0,17221764975064777)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(311266461089251372,314803579965265592),(198078657056796327,226375608064910089),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,0),(0,10878787173485113),(0,8610882487532388)]

def boxR00LL : Box := [(56593902016227524,75458536021636699),(311266461089251372,314803579965265592),(198078657056796327,212227132560853208),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,0),(0,10878787173485113),(0,8610882487532388)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 10, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,75458536021636699),(311266461089251372,314803579965265592),(212227132560853208,226375608064910089),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,0),(0,10878787173485113),(0,8610882487532388)]

def boxR00LRL : Box := [(56593902016227524,75458536021636699),(311266461089251372,314803579965265592),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,0),(0,10878787173485113),(0,8610882487532388)]

theorem exactR00LRL : native3View.lookup (723,326,2,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(723,326,2,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(56593902016227524,75458536021636699),(311266461089251372,314803579965265592),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,0),(0,10878787173485113),(0,8610882487532388)]

theorem exactR00LRR : native3View.lookup (723,326,3,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(723,326,3,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 3 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,75458536021636699),(311266461089251372,314803579965265592),(198078657056796327,226375608064910089),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,0),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 10, 11]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (723,326,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(311266461089251372,314803579965265592),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,0),(0,10878787173485113),(0,17221764975064777)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(311266461089251372,314803579965265592),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,0),(0,10878787173485113),(0,8610882487532388)]

def boxR01LL : Box := [(56593902016227524,75458536021636699),(311266461089251372,314803579965265592),(198078657056796327,212227132560853208),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,0),(0,10878787173485113),(0,8610882487532388)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(56593902016227524,75458536021636699),(311266461089251372,314803579965265592),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,0),(0,10878787173485113),(0,8610882487532388)]

def boxR01LRL : Box := [(56593902016227524,75458536021636699),(311266461089251372,314803579965265592),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,0),(0,10878787173485113),(0,8610882487532388)]

theorem exactR01LRL : native3View.lookup (723,326,5,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(723,326,5,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(56593902016227524,75458536021636699),(311266461089251372,314803579965265592),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,0),(0,10878787173485113),(0,8610882487532388)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 5, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 3 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,75458536021636699),(311266461089251372,314803579965265592),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,0),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 9, 10]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (723,326,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(314803579965265592,318340698841279812),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,0),(0,5439393586742556),(0,8610882487532388)]

def boxR02L : Box := [(56593902016227524,58951981266903670),(314803579965265592,318340698841279812),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,8610882487532388)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 9, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (1,1) (.branch (0,0) .done (.branch (0,1) .done (.branch (1,0) (.branch (1,3) .done .done) .done))) .done) .done) .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(56593902016227524,58951981266903670),(314803579965265592,318340698841279812),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-4305441243766195,0),(0,5439393586742556),(0,8610882487532388)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 5, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (723,366,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(314803579965265592,318340698841279812),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,0),(0,5439393586742556),(0,8610882487532388)]

def boxR03L : Box := [(56593902016227524,58951981266903670),(314803579965265592,318340698841279812),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,8610882487532388)]

def boxR03LL : Box := [(56593902016227524,58951981266903670),(314803579965265592,318340698841279812),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,4305441243766194)]

def boxR03LLL : Box := [(56593902016227524,58951981266903670),(314803579965265592,318340698841279812),(212227132560853208,219301370312881648),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,4305441243766194)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 5, 10]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(56593902016227524,58951981266903670),(314803579965265592,318340698841279812),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,4305441243766194)]

theorem exactR03LLR : native3View.lookup (723,366,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(723,366,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(56593902016227524,58951981266903670),(314803579965265592,318340698841279812),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 10]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,58951981266903670),(314803579965265592,318340698841279812),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-4305441243766195,0),(0,5439393586742556),(0,8610882487532388)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 5, 10]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (723,366,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(198078657056796327,226375608064910089),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(0,17221764975064777)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(198078657056796327,226375608064910089),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(0,8610882487532388)]

def boxR04LL : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(198078657056796327,212227132560853208),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(0,8610882487532388)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 1, 10, 11]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(212227132560853208,226375608064910089),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(0,8610882487532388)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,1) (.branch (1,1) (.branch (2,3) .done .done) .done) .done) .done)

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(198078657056796327,226375608064910089),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (723,394,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(0,17221764975064777)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(0,8610882487532388)]

def boxR05LL : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(198078657056796327,212227132560853208),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(0,8610882487532388)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(0,8610882487532388)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (723,394,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(0,10878787173485113),(0,8610882487532388)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(0,5439393586742556),(0,8610882487532388)]

def boxR06LL : Box := [(66026219018932111,70742377520284405),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(0,5439393586742556),(0,4305441243766194)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 10]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(66026219018932111,70742377520284405),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,70742377520284405),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(0,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 10]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (723,399,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,58951981266903670),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,0),(0,5439393586742556),(0,8610882487532388)]

def boxR07L : Box := [(56593902016227524,58951981266903670),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,8610882487532388)]

def boxR07LL : Box := [(56593902016227524,58951981266903670),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,4305441243766194)]

def boxR07LLL : Box := [(56593902016227524,58951981266903670),(321877817717294032,325414936593308252),(212227132560853208,219301370312881648),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,4305441243766194)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 10]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(56593902016227524,58951981266903670),(321877817717294032,325414936593308252),(219301370312881648,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,4305441243766194)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 9, 5, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (1,1) (.branch (0,1) .done (.branch (0,0) .done .done)) .done) .done) .done)

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(56593902016227524,58951981266903670),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,58951981266903670),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-4305441243766195,0),(0,5439393586742556),(0,8610882487532388)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 10]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (723,423,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,58951981266903670),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,0),(5439393586742556,10878787173485113),(0,8610882487532388)]

def boxR08L : Box := [(56593902016227524,58951981266903670),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,8610882487532388)]

def boxR08LL : Box := [(56593902016227524,58951981266903670),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,4305441243766194)]

def boxR08LLL : Box := [(56593902016227524,58951981266903670),(321877817717294032,325414936593308252),(212227132560853208,219301370312881648),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,4305441243766194)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 1, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(56593902016227524,58951981266903670),(321877817717294032,325414936593308252),(219301370312881648,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,4305441243766194)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(56593902016227524,58951981266903670),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 10]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,58951981266903670),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-4305441243766195,0),(5439393586742556,10878787173485113),(0,8610882487532388)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (723,423,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,58951981266903670),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,0),(5439393586742556,10878787173485113),(0,8610882487532388)]

def boxR09L : Box := [(56593902016227524,58951981266903670),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,8610882487532388)]

def boxR09LL : Box := [(56593902016227524,58951981266903670),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 1, 4, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(56593902016227524,58951981266903670),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 10]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(56593902016227524,58951981266903670),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-4305441243766195,0),(5439393586742556,10878787173485113),(0,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (723,423,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,58951981266903670),(318340698841279812,321877817717294032),(212227132560853208,226375608064910089),(0,5439393586742556),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,8610882487532388)]

def boxR10L : Box := [(56593902016227524,58951981266903670),(318340698841279812,321877817717294032),(212227132560853208,226375608064910089),(0,5439393586742556),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]

def boxR10LL : Box := [(56593902016227524,58951981266903670),(318340698841279812,321877817717294032),(212227132560853208,219301370312881648),(0,5439393586742556),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 10]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(56593902016227524,58951981266903670),(318340698841279812,321877817717294032),(219301370312881648,226375608064910089),(0,5439393586742556),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]

def boxR10LRL : Box := [(56593902016227524,58951981266903670),(318340698841279812,321877817717294032),(219301370312881648,226375608064910089),(0,2719696793371278),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done))

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,321877817717294032),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]

theorem exactR10LRR : native3View.lookup (723,446,0,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(723,446,0,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,58951981266903670),(318340698841279812,321877817717294032),(212227132560853208,226375608064910089),(0,5439393586742556),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 9, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (723,446,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,58951981266903670),(318340698841279812,321877817717294032),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,8610882487532388)]

def boxR11L : Box := [(56593902016227524,58951981266903670),(318340698841279812,321877817717294032),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]

def boxR11LL : Box := [(56593902016227524,58951981266903670),(318340698841279812,321877817717294032),(212227132560853208,219301370312881648),(5439393586742556,10878787173485113),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(56593902016227524,58951981266903670),(318340698841279812,321877817717294032),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 9, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 3 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,58951981266903670),(318340698841279812,321877817717294032),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (723,446,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(198078657056796327,226375608064910089),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(0,17221764975064777)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(198078657056796327,226375608064910089),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(0,8610882487532388)]

def boxR12LL : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(198078657056796327,212227132560853208),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(0,8610882487532388)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 9, 1, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(212227132560853208,226375608064910089),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(0,8610882487532388)]

def boxR12LRL : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(0,8610882487532388)]

theorem exactR12LRL : native3View.lookup (723,459,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(723,459,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(0,8610882487532388)]

theorem exactR12LRR : native3View.lookup (723,459,1,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(723,459,1,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 3 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(198078657056796327,226375608064910089),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (723,459,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(0,17221764975064777)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(0,8610882487532388)]

def boxR13LL : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(198078657056796327,212227132560853208),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(0,8610882487532388)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 10]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(0,8610882487532388)]

def boxR13LRL : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(0,8610882487532388)]

theorem exactR13LRL : native3View.lookup (723,459,2,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(723,459,2,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(0,8610882487532388)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 10]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 3 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 10]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (723,459,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,61310060517579817),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(0,10878787173485113),(0,8610882487532388)]

def boxR14L : Box := [(56593902016227524,61310060517579817),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(0,5439393586742556),(0,8610882487532388)]

def boxR14LL : Box := [(56593902016227524,61310060517579817),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(0,5439393586742556),(0,4305441243766194)]

def boxR14LLL : Box := [(56593902016227524,61310060517579817),(321877817717294032,325414936593308252),(212227132560853208,219301370312881648),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(0,5439393586742556),(0,4305441243766194)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 10]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(56593902016227524,61310060517579817),(321877817717294032,325414936593308252),(219301370312881648,226375608064910089),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(0,5439393586742556),(0,4305441243766194)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 9, 5, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(56593902016227524,61310060517579817),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(56593902016227524,61310060517579817),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(0,8610882487532388)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 10]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (723,465,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,61310060517579817),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(0,10878787173485113),(0,8610882487532388)]

def boxR15L : Box := [(56593902016227524,61310060517579817),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(0,5439393586742556),(0,8610882487532388)]

def boxR15LL : Box := [(56593902016227524,61310060517579817),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(0,5439393586742556),(0,4305441243766194)]

def boxR15LLL : Box := [(56593902016227524,61310060517579817),(321877817717294032,325414936593308252),(212227132560853208,219301370312881648),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(0,5439393586742556),(0,4305441243766194)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 10]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(56593902016227524,61310060517579817),(321877817717294032,325414936593308252),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(0,5439393586742556),(0,4305441243766194)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 9, 5, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(56593902016227524,61310060517579817),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,61310060517579817),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(0,8610882487532388)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 10]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (723,465,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0723B001
