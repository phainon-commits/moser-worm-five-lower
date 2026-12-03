import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B090
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,10611356628042660),(155633230544625685,162707468296654125),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,679924198342819),(2152720621883097,2690900777353871)]

def boxR00L : Box := [(9432317002704587,10611356628042660),(155633230544625685,159170349420639905),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,679924198342819),(2152720621883097,2690900777353871)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(9432317002704587,10611356628042660),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,679924198342819),(2152720621883097,2690900777353871)]

def boxR00RL : Box := [(9432317002704587,10611356628042660),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(5439393586742556,6799241983428195),(10763603109415485,12916323731298582),(0,679924198342819),(2152720621883097,2690900777353871)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(9432317002704587,10611356628042660),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(6799241983428195,8159090380113834),(10763603109415485,12916323731298582),(0,679924198342819),(2152720621883097,2690900777353871)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,10317,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(679924198342819,1359848396685639),(2152720621883097,3229080932824645)]

def boxR01L : Box := [(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(679924198342819,1359848396685639),(2152720621883097,3229080932824645)]

def boxR01RL : Box := [(9432317002704587,11790396253380733),(155633230544625685,159170349420639905),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(679924198342819,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(9432317002704587,11790396253380733),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(679924198342819,1359848396685639),(2152720621883097,3229080932824645)]

def boxR01RRL : Box := [(9432317002704587,11790396253380733),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(5439393586742556,6799241983428195),(10763603109415485,12916323731298582),(679924198342819,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(9432317002704587,11790396253380733),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(6799241983428195,8159090380113834),(10763603109415485,12916323731298582),(679924198342819,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,10321,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(679924198342819,1359848396685639),(2152720621883097,3229080932824645)]

def boxR02L : Box := [(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(679924198342819,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,10321,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,11790396253380733),(141484755040568805,148558992792597245),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR03L : Box := [(9432317002704587,11790396253380733),(141484755040568805,148558992792597245),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) .done (.branch (2,1) (.branch (0,1) .done .done) .done))

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(9432317002704587,11790396253380733),(141484755040568805,148558992792597245),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,10346,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,11790396253380733),(141484755040568805,148558992792597245),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR04L : Box := [(9432317002704587,11790396253380733),(141484755040568805,148558992792597245),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR04LL : Box := [(9432317002704587,11790396253380733),(141484755040568805,145021873916583025),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (1,0) .done .done) .done)

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(9432317002704587,11790396253380733),(145021873916583025,148558992792597245),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR04LRL : Box := [(9432317002704587,11790396253380733),(145021873916583025,148558992792597245),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR04LRL : native3View.lookup (382,10346,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10346,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(9432317002704587,11790396253380733),(145021873916583025,148558992792597245),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(9432317002704587,11790396253380733),(141484755040568805,148558992792597245),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (2,1) (.branch (2,0) .done (.branch (0,3) (.branch (2,3) .done .done) .done)) .done))) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,10346,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR05L : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR05LL : Box := [(9432317002704587,11790396253380733),(148558992792597245,152096111668611465),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR05LLL : Box := [(9432317002704587,11790396253380733),(148558992792597245,152096111668611465),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(9432317002704587,11790396253380733),(148558992792597245,152096111668611465),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR05LLR : native3View.lookup (382,10346,1,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10346,1,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(9432317002704587,11790396253380733),(152096111668611465,155633230544625685),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR05RL : Box := [(9432317002704587,11790396253380733),(148558992792597245,152096111668611465),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR05RLL : Box := [(9432317002704587,11790396253380733),(148558992792597245,152096111668611465),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,6799241983428195),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(9432317002704587,11790396253380733),(148558992792597245,152096111668611465),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(6799241983428195,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR05RLR : native3View.lookup (382,10346,2,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10346,2,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(9432317002704587,11790396253380733),(152096111668611465,155633230544625685),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR05RRL : Box := [(9432317002704587,11790396253380733),(152096111668611465,155633230544625685),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,6799241983428195),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR05RRL : native3View.lookup (382,10346,3,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10346,3,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(9432317002704587,11790396253380733),(152096111668611465,155633230544625685),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(6799241983428195,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR05RRR : native3View.lookup (382,10346,4,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10346,4,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 5 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,10346,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR06L : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR06RL : Box := [(9432317002704587,11790396253380733),(148558992792597245,152096111668611465),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR06RLL : Box := [(9432317002704587,11790396253380733),(148558992792597245,152096111668611465),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,9518938776799473),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR06RLL : native3View.lookup (382,10346,5,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10346,5,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(9432317002704587,11790396253380733),(148558992792597245,152096111668611465),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(9518938776799473,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR06RLR : native3View.lookup (382,10346,6,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10346,6,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(9432317002704587,11790396253380733),(152096111668611465,155633230544625685),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR06RRL : Box := [(9432317002704587,11790396253380733),(152096111668611465,155633230544625685),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,9518938776799473),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR06RRL : native3View.lookup (382,10346,7,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10346,7,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(9432317002704587,11790396253380733),(152096111668611465,155633230544625685),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(9518938776799473,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR06RRR : native3View.lookup (382,10346,8,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10346,8,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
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

theorem source_R06 : hybridView.lookup (382,10346,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,10611356628042660),(155633230544625685,162707468296654125),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,679924198342819),(2152720621883097,2690900777353871)]

def boxR07L : Box := [(9432317002704587,10611356628042660),(155633230544625685,159170349420639905),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,679924198342819),(2152720621883097,2690900777353871)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 1, 11, 6, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(9432317002704587,10611356628042660),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,679924198342819),(2152720621883097,2690900777353871)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨55064766492990720,[12, 0, 8, 10, 1, 11, 6]⟩,.terminal⟩,⟨⟨12706722844865280,[4, 12, 0, 2, 10, 3, 1]⟩,.terminal⟩,⟨⟨4286104700071936,[6, 12, 0, 2, 10, 3, 1]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,10350,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR08L : Box := [(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR08RL : Box := [(9432317002704587,11790396253380733),(155633230544625685,159170349420639905),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR08RLL : Box := [(9432317002704587,11790396253380733),(155633230544625685,159170349420639905),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,6799241983428195),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 6, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,0) .done (.branch (0,3) .done .done)) .done)

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(9432317002704587,11790396253380733),(155633230544625685,159170349420639905),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(6799241983428195,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR08RLR : native3View.lookup (382,10355,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10355,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(9432317002704587,11790396253380733),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR08RRL : Box := [(9432317002704587,11790396253380733),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,6799241983428195),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR08RRL : native3View.lookup (382,10355,1,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10355,1,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(9432317002704587,11790396253380733),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(6799241983428195,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR08RRR : native3View.lookup (382,10355,2,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10355,2,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,10355,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR09L : Box := [(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR09RL : Box := [(9432317002704587,11790396253380733),(155633230544625685,159170349420639905),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR09RLL : Box := [(9432317002704587,11790396253380733),(155633230544625685,159170349420639905),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,9518938776799473),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR09RLL : native3View.lookup (382,10355,3,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10355,3,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(9432317002704587,11790396253380733),(155633230544625685,159170349420639905),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(9518938776799473,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(9432317002704587,11790396253380733),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR09RRL : Box := [(9432317002704587,11790396253380733),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,9518938776799473),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR09RRL : native3View.lookup (382,10355,4,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10355,4,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(9432317002704587,11790396253380733),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(9518938776799473,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR09RRR : native3View.lookup (382,10355,5,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10355,5,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,10355,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR10L : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR10LL : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR10LRL : Box := [(9432317002704587,11790396253380733),(148558992792597245,152096111668611465),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(9432317002704587,11790396253380733),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR10LRR : native3View.lookup (382,10356,0,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10356,0,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 1 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR10RL : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR10RRL : Box := [(9432317002704587,11790396253380733),(148558992792597245,152096111668611465),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(9432317002704587,11790396253380733),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR10RRR : native3View.lookup (382,10356,1,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10356,1,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 1 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,10356,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR11L : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,17221764975064777),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR11RL : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(15069044353181679,17221764975064777),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,10356,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR12L : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 7]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,10362,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(11790396253380733,14148475504056880),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR13L : Box := [(11790396253380733,14148475504056880),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR13LL : Box := [(11790396253380733,14148475504056880),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR13LLL : Box := [(11790396253380733,14148475504056880),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(11790396253380733,14148475504056880),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

theorem exactR13LLR : native3View.lookup (382,10365,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10365,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(11790396253380733,14148475504056880),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR13LRL : Box := [(11790396253380733,14148475504056880),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(11790396253380733,14148475504056880),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(11790396253380733,14148475504056880),(162707468296654125,169781706048682566),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR13RL : Box := [(11790396253380733,14148475504056880),(162707468296654125,169781706048682566),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(11790396253380733,14148475504056880),(162707468296654125,169781706048682566),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,10365,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(11790396253380733,14148475504056880),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR14L : Box := [(11790396253380733,14148475504056880),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(11790396253380733,14148475504056880),(162707468296654125,169781706048682566),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,10365,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,5439393586742556),(0,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15LL : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR15LRL : native3View.lookup (382,10368,0,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10368,0,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 4, 12]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,0) .done .done))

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
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR15RRL : native3View.lookup (382,10368,1,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10368,1,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 4, 12]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,0) .done .done))

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 1 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,10368,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B090
