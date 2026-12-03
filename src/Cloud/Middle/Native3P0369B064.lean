import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B064
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(63668139768255964,66026219018932111),(205152894808824767,206921454246831877),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR00LLL : Box := [(63668139768255964,66026219018932111),(205152894808824767,206921454246831877),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,8839014578456653),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR00LLL : native3View.lookup (369,2734,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2734,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(63668139768255964,66026219018932111),(205152894808824767,206921454246831877),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8839014578456653,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR00LLR : native3View.lookup (369,2734,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2734,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR00LRL : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,8839014578456653),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨25363823385327360,[3, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨16405764025463552,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨472305554913024,[0, 8, 10, 3, 6]⟩,.terminal⟩,⟨⟨2196752168227328,[6, 0, 7, 8, 10, 3]⟩,.terminal⟩,⟨⟨3047212777207808,[10, 11, 6, 12, 0, 2]⟩,.terminal⟩,⟨⟨10573377520850688,[6, 0, 9, 7, 8, 10, 3]⟩,.terminal⟩,⟨⟨13998358605938176,[11, 6, 12, 0, 9, 7, 8, 10]⟩,.terminal⟩] (.branch (0,0) (.branch (0,1) .done (.branch (1,3) (.branch (0,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done)) .done)) .done)

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8839014578456653,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR00LRR : native3View.lookup (369,2734,2,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2734,2,0),boxR00LRR,exactR00LRR,hit⟩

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

def boxR00R : Box := [(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR00RL : Box := [(63668139768255964,66026219018932111),(205152894808824767,206921454246831877),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 6]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR00RRL : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,8839014578456653),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨25363823385327360,[3, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨16405764025463552,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨472305554913024,[0, 8, 10, 3, 6]⟩,.terminal⟩,⟨⟨2196752168227328,[6, 0, 7, 8, 10, 3]⟩,.terminal⟩,⟨⟨3047212777207808,[10, 11, 6, 12, 0, 2]⟩,.terminal⟩,⟨⟨10573377520850688,[6, 0, 9, 7, 8, 10, 3]⟩,.terminal⟩,⟨⟨13998358605938176,[11, 6, 12, 0, 9, 7, 8, 10]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8839014578456653,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR00RRR : native3View.lookup (369,2734,3,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2734,3,0),boxR00RRR,exactR00RRR,hit⟩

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

theorem source_R00 : hybridView.lookup (369,2734,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨25363823385327360,[3, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨16405764025463552,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨472305554913024,[0, 8, 10, 3, 6]⟩,.terminal⟩,⟨⟨2196752168227328,[6, 0, 7, 8, 10, 3]⟩,.terminal⟩,⟨⟨3047212777207808,[10, 11, 6, 12, 0, 2]⟩,.terminal⟩,⟨⟨10573377520850688,[6, 0, 9, 7, 8, 10, 3]⟩,.terminal⟩,⟨⟨13998358605938176,[11, 6, 12, 0, 9, 7, 8, 10]⟩,.terminal⟩] (.branch (0,0) (.branch (1,3) .done .done) .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR01RL : Box := [(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨25363823385327360,[3, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨16405764025463552,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨472305554913024,[0, 8, 10, 3, 6]⟩,.terminal⟩,⟨⟨2196752168227328,[6, 0, 7, 8, 10, 3]⟩,.terminal⟩,⟨⟨3047212777207808,[10, 11, 6, 12, 0, 2]⟩,.terminal⟩,⟨⟨10573377520850688,[6, 0, 9, 7, 8, 10, 3]⟩,.terminal⟩,⟨⟨13998358605938176,[11, 6, 12, 0, 9, 7, 8, 10]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR01RRL : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-7534522176590841),(8159090380113834,8839014578456653),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-7534522176590841),(8839014578456653,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨25363823385327360,[3, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨16405764025463552,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨472305554913024,[0, 8, 10, 3, 6]⟩,.terminal⟩,⟨⟨2196752168227328,[6, 0, 7, 8, 10, 3]⟩,.terminal⟩,⟨⟨3047212777207808,[10, 11, 6, 12, 0, 2]⟩,.terminal⟩,⟨⟨10573377520850688,[6, 0, 9, 7, 8, 10, 3]⟩,.terminal⟩,⟨⟨13998358605938176,[11, 6, 12, 0, 9, 7, 8, 10]⟩,.terminal⟩] (.branch (0,0) (.branch (1,3) .done .done) .done)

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

theorem source_R01 : hybridView.lookup (369,2734,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(205152894808824767,206921454246831877),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨28987043653881856,[0, 8, 3, 6]⟩,.terminal⟩,⟨⟨18802882800358912,[0, 8, 3, 6, 12]⟩,.terminal⟩,⟨⟨19162482783219456,[0, 8, 3, 11, 6]⟩,.terminal⟩,⟨⟨5105184800467712,[0, 2, 8, 3, 6]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR02RL : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR02RLL : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨28987043653881856,[0, 8, 3, 6]⟩,.terminal⟩,⟨⟨18802882800358912,[0, 8, 3, 6, 12]⟩,.terminal⟩,⟨⟨19162482783219456,[0, 8, 3, 11, 6]⟩,.terminal⟩,⟨⟨5105184800467712,[0, 2, 8, 3, 6]⟩,.terminal⟩] (.branch (2,1) (.branch (1,3) .done (.branch (0,0) (.branch (0,3) .done (.branch (1,0) (.branch (0,1) .done .done) .done)) .done)) .done)

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR02RLR : native3View.lookup (369,2735,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2735,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 7 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨28987043653881856,[0, 8, 3, 6]⟩,.terminal⟩,⟨⟨18802882800358912,[0, 8, 3, 6, 12]⟩,.terminal⟩,⟨⟨19162482783219456,[0, 8, 3, 11, 6]⟩,.terminal⟩,⟨⟨5105184800467712,[0, 2, 8, 3, 6]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (369,2735,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(63668139768255964,66026219018932111),(205152894808824767,206921454246831877),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨28987043653881856,[0, 8, 3, 6]⟩,.terminal⟩,⟨⟨18802882800358912,[0, 8, 3, 6, 12]⟩,.terminal⟩,⟨⟨19162482783219456,[0, 8, 3, 11, 6]⟩,.terminal⟩,⟨⟨5105184800467712,[0, 2, 8, 3, 6]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR03RL : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10198862975142293),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR03RLL : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10198862975142293),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨28987043653881856,[0, 8, 3, 6]⟩,.terminal⟩,⟨⟨18802882800358912,[0, 8, 3, 6, 12]⟩,.terminal⟩,⟨⟨19162482783219456,[0, 8, 3, 11, 6]⟩,.terminal⟩,⟨⟨5105184800467712,[0, 2, 8, 3, 6]⟩,.terminal⟩] (.branch (2,1) (.branch (1,3) .done (.branch (0,0) (.branch (0,3) .done (.branch (1,0) (.branch (0,1) .done .done) .done)) .done)) .done)

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10198862975142293),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR03RLR : native3View.lookup (369,2735,1,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2735,1,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 7 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(10198862975142293,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨28987043653881856,[0, 8, 3, 6]⟩,.terminal⟩,⟨⟨18802882800358912,[0, 8, 3, 6, 12]⟩,.terminal⟩,⟨⟨19162482783219456,[0, 8, 3, 11, 6]⟩,.terminal⟩,⟨⟨5105184800467712,[0, 2, 8, 3, 6]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (369,2735,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(63668139768255964,66026219018932111),(205152894808824767,206921454246831877),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨28987043653881856,[0, 8, 3, 6]⟩,.terminal⟩,⟨⟨18802882800358912,[0, 8, 3, 6, 12]⟩,.terminal⟩,⟨⟨19162482783219456,[0, 8, 3, 11, 6]⟩,.terminal⟩,⟨⟨5105184800467712,[0, 2, 8, 3, 6]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR04RL : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR04RLL : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-9687242798473938),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]

theorem exactR04RLL : native3View.lookup (369,2735,2,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2735,2,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-9687242798473938),(4759469388399736,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR04RLR : native3View.lookup (369,2735,3,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2735,3,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 7 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨28987043653881856,[0, 8, 3, 6]⟩,.terminal⟩,⟨⟨18802882800358912,[0, 8, 3, 6, 12]⟩,.terminal⟩,⟨⟨19162482783219456,[0, 8, 3, 11, 6]⟩,.terminal⟩,⟨⟨5105184800467712,[0, 2, 8, 3, 6]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (369,2735,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR05L : Box := [(63668139768255964,66026219018932111),(205152894808824767,206921454246831877),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨28987043653881856,[0, 8, 3, 6]⟩,.terminal⟩,⟨⟨18802882800358912,[0, 8, 3, 6, 12]⟩,.terminal⟩,⟨⟨19162482783219456,[0, 8, 3, 11, 6]⟩,.terminal⟩,⟨⟨5105184800467712,[0, 2, 8, 3, 6]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR05RL : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10198862975142293),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR05RLL : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10198862975142293),(-9687242798473938,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]

theorem exactR05RLL : native3View.lookup (369,2735,4,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2735,4,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10198862975142293),(-9687242798473938,-8610882487532389),(4759469388399736,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 6]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(10198862975142293,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨28987043653881856,[0, 8, 3, 6]⟩,.terminal⟩,⟨⟨18802882800358912,[0, 8, 3, 6, 12]⟩,.terminal⟩,⟨⟨19162482783219456,[0, 8, 3, 11, 6]⟩,.terminal⟩,⟨⟨5105184800467712,[0, 2, 8, 3, 6]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (369,2735,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(64847179393594037,66026219018932111),(208690013684838987,210458573122846097),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8839014578456653,9518938776799473),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

def boxR06L : Box := [(64847179393594037,66026219018932111),(208690013684838987,210458573122846097),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8839014578456653,9518938776799473),(-9687242798473938,-9149062643003164),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨48113053828753920,[3, 6, 12, 0, 7, 8]⟩,.terminal⟩,⟨⟨17554810639385856,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨6389729569788160,[0, 8, 10, 3, 6]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(64847179393594037,66026219018932111),(208690013684838987,210458573122846097),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8839014578456653,9518938776799473),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

def boxR06RL : Box := [(64847179393594037,66026219018932111),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8839014578456653,9518938776799473),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 6, 12]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(64847179393594037,66026219018932111),(209574293403842542,210458573122846097),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8839014578456653,9518938776799473),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

def boxR06RRL : Box := [(64847179393594037,66026219018932111),(209574293403842542,210458573122846097),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8839014578456653,9178976677628063),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

theorem exactR06RRL : native3View.lookup (369,2757,2,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2757,2,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(64847179393594037,66026219018932111),(209574293403842542,210458573122846097),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9178976677628063,9518938776799473),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

theorem exactR06RRR : native3View.lookup (369,2757,3,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2757,3,0),boxR06RRR,exactR06RRR,hit⟩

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

theorem source_R06 : hybridView.lookup (369,2757,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8839014578456653,9518938776799473),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

def boxR07L : Box := [(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8839014578456653,9518938776799473),(-9687242798473938,-9149062643003164),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨48113053828753920,[3, 6, 12, 0, 7, 8]⟩,.terminal⟩,⟨⟨17554810639385856,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨6389729569788160,[0, 8, 10, 3, 6]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8839014578456653,9518938776799473),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

def boxR07RL : Box := [(64847179393594037,66026219018932111),(210458573122846097,211342852841849652),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8839014578456653,9518938776799473),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

def boxR07RLL : Box := [(64847179393594037,66026219018932111),(210458573122846097,211342852841849652),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8839014578456653,9178976677628063),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

theorem exactR07RLL : native3View.lookup (369,2757,8,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2757,8,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(64847179393594037,66026219018932111),(210458573122846097,211342852841849652),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9178976677628063,9518938776799473),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

theorem exactR07RLR : native3View.lookup (369,2757,9,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2757,9,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(64847179393594037,66026219018932111),(211342852841849652,212227132560853208),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8839014578456653,9518938776799473),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

def boxR07RRL : Box := [(64847179393594037,66026219018932111),(211342852841849652,212227132560853208),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8839014578456653,9178976677628063),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

theorem exactR07RRL : native3View.lookup (369,2757,10,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2757,10,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(64847179393594037,66026219018932111),(211342852841849652,212227132560853208),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9178976677628063,9518938776799473),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

theorem exactR07RRR : native3View.lookup (369,2757,11,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2757,11,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 5 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,2757,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9518938776799473,10198862975142293),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

def boxR08L : Box := [(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9518938776799473,10198862975142293),(-9687242798473938,-9149062643003164),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨48113053828753920,[3, 6, 12, 0, 7, 8]⟩,.terminal⟩,⟨⟨17554810639385856,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨6389729569788160,[0, 8, 10, 3, 6]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9518938776799473,10198862975142293),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

def boxR08RL : Box := [(64847179393594037,66026219018932111),(210458573122846097,211342852841849652),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9518938776799473,10198862975142293),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

def boxR08RLL : Box := [(64847179393594037,66026219018932111),(210458573122846097,211342852841849652),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9518938776799473,9858900875970883),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

theorem exactR08RLL : native3View.lookup (369,2757,14,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2757,14,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(64847179393594037,66026219018932111),(210458573122846097,211342852841849652),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9858900875970883,10198862975142293),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(64847179393594037,66026219018932111),(211342852841849652,212227132560853208),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9518938776799473,10198862975142293),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

def boxR08RRL : Box := [(64847179393594037,66026219018932111),(211342852841849652,212227132560853208),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9518938776799473,9858900875970883),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

theorem exactR08RRL : native3View.lookup (369,2757,15,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2757,15,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(64847179393594037,66026219018932111),(211342852841849652,212227132560853208),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9858900875970883,10198862975142293),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

theorem exactR08RRR : native3View.lookup (369,2757,16,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2757,16,0),boxR08RRR,exactR08RRR,hit⟩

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

theorem source_R08 : hybridView.lookup (369,2757,6,0) = some boxR08 := by native_decide

def boxR09 : Box := [(64847179393594037,66026219018932111),(205152894808824767,208690013684838987),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR09L : Box := [(64847179393594037,66026219018932111),(205152894808824767,208690013684838987),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(64847179393594037,66026219018932111),(205152894808824767,208690013684838987),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR09RL : Box := [(64847179393594037,66026219018932111),(205152894808824767,206921454246831877),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(64847179393594037,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR09RRL : Box := [(64847179393594037,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,8839014578456653),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(64847179393594037,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8839014578456653,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR09RRR : native3View.lookup (369,2759,0,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2759,0,0),boxR09RRR,exactR09RRR,hit⟩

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

theorem source_R09 : hybridView.lookup (369,2759,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(64847179393594037,66026219018932111),(205152894808824767,208690013684838987),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR10L : Box := [(64847179393594037,66026219018932111),(205152894808824767,208690013684838987),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(64847179393594037,66026219018932111),(205152894808824767,208690013684838987),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR10RL : Box := [(64847179393594037,66026219018932111),(205152894808824767,206921454246831877),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(64847179393594037,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR10RRL : Box := [(64847179393594037,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10198862975142293),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR10RRL : native3View.lookup (369,2759,1,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2759,1,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(64847179393594037,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(10198862975142293,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR10RRR : native3View.lookup (369,2759,2,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2759,2,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 5 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,2759,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(64847179393594037,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR11L : Box := [(64847179393594037,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(64847179393594037,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR11RL : Box := [(64847179393594037,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR11RLL : Box := [(64847179393594037,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,8839014578456653),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR11RLL : native3View.lookup (369,2759,3,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2759,3,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(64847179393594037,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8839014578456653,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR11RLR : native3View.lookup (369,2759,4,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2759,4,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR11RRL : Box := [(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,8839014578456653),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR11RRL : native3View.lookup (369,2759,5,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2759,5,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8839014578456653,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR11RRR : native3View.lookup (369,2759,6,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2759,6,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 5 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,2759,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(64847179393594037,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR12L : Box := [(64847179393594037,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(64847179393594037,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR12RL : Box := [(64847179393594037,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR12RLL : Box := [(64847179393594037,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10198862975142293),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR12RLL : native3View.lookup (369,2759,7,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2759,7,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(64847179393594037,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(10198862975142293,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR12RLR : native3View.lookup (369,2759,8,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2759,8,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR12RRL : Box := [(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10198862975142293),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR12RRL : native3View.lookup (369,2759,9,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2759,9,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(10198862975142293,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR12RRR : native3View.lookup (369,2759,10,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2759,10,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,2759,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(64847179393594037,66026219018932111),(208690013684838987,212227132560853208),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]

def boxR13L : Box := [(64847179393594037,66026219018932111),(208690013684838987,210458573122846097),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨29144497607969792,[6, 0, 7, 8, 10, 1, 3]⟩,.terminal⟩,⟨⟨22823014991920128,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨12035686707576576,[3, 6, 12, 0, 7, 8]⟩,.terminal⟩,⟨⟨8054394730461440,[0, 8, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]

def boxR13RL : Box := [(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,8839014578456653),(-9687242798473938,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]

def boxR13RLL : Box := [(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,8839014578456653),(-9687242798473938,-9149062643003164),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,8839014578456653),(-9149062643003164,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]

theorem exactR13RLR : native3View.lookup (369,2761,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2761,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8839014578456653,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]

def boxR13RRL : Box := [(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8839014578456653,9518938776799473),(-9687242798473938,-9149062643003164),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8839014578456653,9518938776799473),(-9149062643003164,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]

theorem exactR13RRR : native3View.lookup (369,2761,1,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2761,1,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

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

theorem source_R13 : hybridView.lookup (369,2761,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(63668139768255964,64847179393594037),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR14L : Box := [(63668139768255964,64847179393594037),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR14LL : Box := [(63668139768255964,64847179393594037),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(63668139768255964,64847179393594037),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR14LRL : Box := [(63668139768255964,64847179393594037),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR14LRL : native3View.lookup (369,2765,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2765,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(63668139768255964,64847179393594037),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR14LRR : native3View.lookup (369,2765,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2765,1,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 1 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(63668139768255964,64847179393594037),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR14RL : Box := [(63668139768255964,64847179393594037),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(63668139768255964,64847179393594037),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR14RRL : Box := [(63668139768255964,64847179393594037),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR14RRL : native3View.lookup (369,2765,2,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2765,2,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(63668139768255964,64847179393594037),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR14RRR : native3View.lookup (369,2765,3,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2765,3,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 1 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (369,2765,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63668139768255964,64847179393594037),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR15L : Box := [(63668139768255964,64847179393594037),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR15LL : Box := [(63668139768255964,64847179393594037),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(63668139768255964,64847179393594037),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR15LRL : Box := [(63668139768255964,64847179393594037),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR15LRL : native3View.lookup (369,2765,4,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2765,4,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(63668139768255964,64847179393594037),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR15LRR : native3View.lookup (369,2765,5,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2765,5,0),boxR15LRR,exactR15LRR,hit⟩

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

def boxR15R : Box := [(63668139768255964,64847179393594037),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR15RL : Box := [(63668139768255964,64847179393594037),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(63668139768255964,64847179393594037),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR15RRL : Box := [(63668139768255964,64847179393594037),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR15RRL : native3View.lookup (369,2765,6,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2765,6,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(63668139768255964,64847179393594037),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR15RRR : native3View.lookup (369,2765,7,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2765,7,0),boxR15RRR,exactR15RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (369,2765,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B064
