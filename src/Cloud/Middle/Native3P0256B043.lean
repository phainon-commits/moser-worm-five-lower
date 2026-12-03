import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0256B043
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(61310060517579817,63668139768255964),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(61310060517579817,63668139768255964),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-13598483966856393,-12238635570170754),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR00LLL : native3View.lookup (256,11566,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11566,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(61310060517579817,63668139768255964),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-12238635570170754,-10878787173485114),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR00LLR : native3View.lookup (256,11566,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11566,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(61310060517579817,63668139768255964),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR00LRL : Box := [(61310060517579817,63668139768255964),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-13598483966856393,-12238635570170754),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR00LRL : native3View.lookup (256,11566,2,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11566,2,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(61310060517579817,63668139768255964),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-12238635570170754,-10878787173485114),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR00LRR : native3View.lookup (256,11566,3,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11566,3,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(61310060517579817,63668139768255964),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(61310060517579817,63668139768255964),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-13598483966856393,-12238635570170754),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR00RLL : native3View.lookup (256,11566,4,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11566,4,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(61310060517579817,63668139768255964),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-12238635570170754,-10878787173485114),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(61310060517579817,63668139768255964),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR00RRL : Box := [(61310060517579817,63668139768255964),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-13598483966856393,-12238635570170754),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (1,3) (.branch (0,3) .done (.branch (2,3) (.branch (0,0) .done .done) .done)) .done) .done))

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(61310060517579817,63668139768255964),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-12238635570170754,-10878787173485114),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR00RRR : native3View.lookup (256,11566,5,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11566,5,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (256,11566,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(61310060517579817,63668139768255964),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(61310060517579817,63668139768255964),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-9518938776799475),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR01LLL : native3View.lookup (256,11575,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11575,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(61310060517579817,63668139768255964),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-10763603109415486),(-9518938776799475,-8159090380113836),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(61310060517579817,63668139768255964),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR01LRL : Box := [(61310060517579817,63668139768255964),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-9518938776799475),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR01LRL : native3View.lookup (256,11575,1,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11575,1,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(61310060517579817,63668139768255964),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-10763603109415486),(-9518938776799475,-8159090380113836),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR01LRR : native3View.lookup (256,11575,2,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11575,2,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (256,11575,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-15069044353181680),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def boxR02LL : Box := [(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-15069044353181680),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(63668139768255964,66026219018932111),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-15069044353181680),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def boxR02LRL : Box := [(63668139768255964,66026219018932111),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-10878787173485114,-9518938776799475),(-17221764975064777,-15069044353181680),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

theorem exactR02LRL : native3View.lookup (256,11603,0,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11603,0,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(63668139768255964,66026219018932111),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-9518938776799475,-8159090380113836),(-17221764975064777,-15069044353181680),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-10878787173485114,-8159090380113836),(-15069044353181680,-12916323731298583),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (256,11603,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-8159090380113836,-5439393586742557),(-17221764975064777,-12916323731298583),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def boxR03L : Box := [(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-8159090380113836,-5439393586742557),(-17221764975064777,-15069044353181680),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-8159090380113836,-5439393586742557),(-15069044353181680,-12916323731298583),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (256,11603,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(63668139768255964,66026219018932111),(159170349420639905,162707468296654125),(7074237752028440,8842797190035550),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-9518938776799475),(-15069044353181680,-12916323731298583),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def boxR04L : Box := [(63668139768255964,66026219018932111),(159170349420639905,162707468296654125),(7074237752028440,8842797190035550),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-9518938776799475),(-15069044353181680,-13992684042240132),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def boxR04LL : Box := [(63668139768255964,66026219018932111),(159170349420639905,160938908858647015),(7074237752028440,8842797190035550),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-9518938776799475),(-15069044353181680,-13992684042240132),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨35218017671061760,[0, 8, 5, 1, 6]⟩,.terminal⟩,⟨⟨10151878612184064,[9, 2, 10, 1, 11, 6, 12]⟩,.terminal⟩,⟨⟨22371248712199168,[0, 8, 10, 11, 6]⟩,.terminal⟩,⟨⟨4316449042482944,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(63668139768255964,66026219018932111),(160938908858647015,162707468296654125),(7074237752028440,8842797190035550),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-9518938776799475),(-15069044353181680,-13992684042240132),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def boxR04LRL : Box := [(63668139768255964,66026219018932111),(160938908858647015,162707468296654125),(7074237752028440,8842797190035550),(-14958332363542032,-14278408165199213),(-12916323731298583,-11839963420357035),(-10878787173485114,-9518938776799475),(-15069044353181680,-13992684042240132),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(63668139768255964,66026219018932111),(160938908858647015,162707468296654125),(7074237752028440,8842797190035550),(-14278408165199213,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-9518938776799475),(-15069044353181680,-13992684042240132),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

theorem exactR04LRR : native3View.lookup (256,11611,2,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11611,2,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(63668139768255964,66026219018932111),(159170349420639905,162707468296654125),(7074237752028440,8842797190035550),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (256,11611,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63668139768255964,64847179393594037),(155633230544625685,159170349420639905),(8842797190035550,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-9518938776799475),(-17221764975064777,-15069044353181680),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def boxR05L : Box := [(63668139768255964,64847179393594037),(155633230544625685,159170349420639905),(8842797190035550,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-9518938776799475),(-17221764975064777,-16145404664123229),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(63668139768255964,64847179393594037),(155633230544625685,159170349420639905),(8842797190035550,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-9518938776799475),(-16145404664123229,-15069044353181680),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (256,11615,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63668139768255964,64847179393594037),(159170349420639905,162707468296654125),(8842797190035550,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-9518938776799475),(-17221764975064777,-15069044353181680),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def boxR06L : Box := [(63668139768255964,64847179393594037),(159170349420639905,162707468296654125),(8842797190035550,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-9518938776799475),(-17221764975064777,-16145404664123229),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(63668139768255964,64847179393594037),(159170349420639905,162707468296654125),(8842797190035550,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-9518938776799475),(-16145404664123229,-15069044353181680),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def boxR06RL : Box := [(63668139768255964,64847179393594037),(159170349420639905,160938908858647015),(8842797190035550,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-9518938776799475),(-16145404664123229,-15069044353181680),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def boxR06RLL : Box := [(63668139768255964,64847179393594037),(159170349420639905,160938908858647015),(8842797190035550,10611356628042660),(-14958332363542032,-14278408165199213),(-12916323731298583,-11839963420357035),(-10878787173485114,-9518938776799475),(-16145404664123229,-15069044353181680),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(63668139768255964,64847179393594037),(159170349420639905,160938908858647015),(8842797190035550,10611356628042660),(-14278408165199213,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-9518938776799475),(-16145404664123229,-15069044353181680),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

theorem exactR06RLR : native3View.lookup (256,11615,0,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11615,0,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 3 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(63668139768255964,64847179393594037),(160938908858647015,162707468296654125),(8842797190035550,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-9518938776799475),(-16145404664123229,-15069044353181680),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def boxR06RRL : Box := [(63668139768255964,64847179393594037),(160938908858647015,162707468296654125),(8842797190035550,10611356628042660),(-14958332363542032,-14278408165199213),(-12916323731298583,-11839963420357035),(-10878787173485114,-9518938776799475),(-16145404664123229,-15069044353181680),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(63668139768255964,64847179393594037),(160938908858647015,162707468296654125),(8842797190035550,10611356628042660),(-14278408165199213,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-9518938776799475),(-16145404664123229,-15069044353181680),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

theorem exactR06RRR : native3View.lookup (256,11615,1,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11615,1,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 3 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (256,11615,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR07RLL : Box := [(61310060517579817,63668139768255964),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR07RLL : native3View.lookup (256,11633,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11633,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(61310060517579817,63668139768255964),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR07RLR : native3View.lookup (256,11633,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11633,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 1 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (256,11633,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,63668139768255964),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(61310060517579817,63668139768255964),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR08RLL : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR08RRL : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (256,11652,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,63668139768255964),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR09LLL : native3View.lookup (256,11652,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11652,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR09LLR : native3View.lookup (256,11652,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11652,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,63668139768255964),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (256,11652,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,63668139768255964),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(61310060517579817,63668139768255964),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-15069044353181680),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR10RRL : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-17221764975064777,-15069044353181680),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (256,11676,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-15069044353181680),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR11LLL : native3View.lookup (256,11676,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11676,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR11LLR : native3View.lookup (256,11676,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11676,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR11LRL : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-17221764975064777,-15069044353181680),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR11LRL : native3View.lookup (256,11676,2,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11676,2,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,63668139768255964),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (256,11676,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,63668139768255964),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨59654499658656512,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3534576889817088,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨3071019695378432,[11, 4, 0, 9, 2, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2922281296759808,[0, 8, 2, 5, 1]⟩,.terminal⟩,⟨⟨2875216497316096,[9, 8, 10, 1, 11, 6, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,63668139768255964),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (256,11702,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 8, 2, 1]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (256,11729,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 8, 1]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-17678029156913310,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 8, 5, 10, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-15069044353181680,-13992684042240132),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR14RLL : native3View.lookup (256,11729,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11729,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (256,11729,1,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11729,1,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR14RRL : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-17678029156913310,-16318180760227671),(-15069044353181680,-13992684042240132),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR14RRL : native3View.lookup (256,11729,2,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11729,2,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-17678029156913310,-16318180760227671),(-13992684042240132,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR14RRR : native3View.lookup (256,11729,3,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11729,3,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 6 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (256,11729,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 1]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-15069044353181680,-13992684042240132),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR15RLL : native3View.lookup (256,11729,5,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11729,5,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-13992684042240132,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (256,11729,6,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11729,6,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-15069044353181680,-13992684042240132),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR15RRL : native3View.lookup (256,11729,7,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11729,7,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-13992684042240132,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨22523053651209216,[4, 8, 10, 1, 6]⟩,.terminal⟩,⟨⟨38096730419607808,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨832063971938048,[6, 4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨10605745995172864,[4, 8, 5, 1, 6]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,0) .done (.branch (0,3) .done (.branch (2,0) (.branch (0,1) (.branch (1,3) (.branch (2,3) .done .done) .done) .done) .done))))

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (256,11729,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0256B043
