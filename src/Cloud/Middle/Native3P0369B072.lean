import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B072
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-5381801554707744),(7819128280942424,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-5381801554707744),(7819128280942424,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 2, 3, 6, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-5381801554707744),(7819128280942424,8159090380113834),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR00RL : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-5381801554707744),(7819128280942424,8159090380113834),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (0,1) (.branch (2,3) .done .done) .done) .done)

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-5381801554707744),(7819128280942424,8159090380113834),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

def boxR00RRL : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨14229568339385856,[0, 2, 3, 4]⟩,.terminal⟩,⟨⟨5864733051932416,[0, 8, 3, 6]⟩,.terminal⟩,⟨⟨25052105365763840,[0, 7, 2, 3, 6]⟩,.terminal⟩,⟨⟨26911187280845824,[0, 7, 8, 3, 6]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-5919981710178518,-5381801554707744),(7819128280942424,8159090380113834),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

theorem exactR00RRR : native3View.lookup (369,3065,11,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3065,11,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 4 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (369,3065,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,68384298269608258),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(66026219018932111,68384298269608258),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(66026219018932111,68384298269608258),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR01RL : Box := [(66026219018932111,68384298269608258),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨25991389246750720,[1, 3, 6, 12, 0, 9, 7, 8]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11023629656357632,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨23140047922545152,[3, 6, 12, 0, 2, 10, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10864871206489600,[6, 0, 9, 7, 8, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1037656005784832,[6, 0, 9, 2, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(66026219018932111,68384298269608258),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR01RRL : Box := [(66026219018932111,68384298269608258),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR01RRL : native3View.lookup (369,3072,0,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3072,0,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(66026219018932111,68384298269608258),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨25991389246750720,[1, 3, 6, 12, 0, 9, 7, 8]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11023629656357632,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨23140047922545152,[3, 6, 12, 0, 2, 10, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10864871206489600,[6, 0, 9, 7, 8, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1037656005784832,[6, 0, 9, 2, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 3 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (369,3072,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨27232453979848448,[6, 0, 7, 8, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6906321666074368,[0, 2, 10, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7669430147374080,[0, 8, 10, 1, 11, 6]⟩,.terminal⟩,⟨⟨11944018336101632,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨4609344173016320,[11, 6, 12, 0, 8, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11903303391231232,[6, 0, 2, 8, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1792722344281856,[0, 8, 10, 1, 11, 4]⟩,.terminal⟩] (.branch (2,0) (.branch (1,1) .done .done) .done)

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR02LRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 6]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨27232453979848448,[6, 0, 7, 8, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6906321666074368,[0, 2, 10, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7669430147374080,[0, 8, 10, 1, 11, 6]⟩,.terminal⟩,⟨⟨11944018336101632,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨4609344173016320,[11, 6, 12, 0, 8, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11903303391231232,[6, 0, 2, 8, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1792722344281856,[0, 8, 10, 1, 11, 4]⟩,.terminal⟩] (.branch (2,0) (.branch (1,1) (.branch (1,3) .done (.branch (0,3) .done .done)) .done) .done)

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 4 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨27232453979848448,[6, 0, 7, 8, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6906321666074368,[0, 2, 10, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7669430147374080,[0, 8, 10, 1, 11, 6]⟩,.terminal⟩,⟨⟨11944018336101632,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨4609344173016320,[11, 6, 12, 0, 8, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11903303391231232,[6, 0, 2, 8, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1792722344281856,[0, 8, 10, 1, 11, 4]⟩,.terminal⟩] (.branch (2,0) (.branch (1,1) (.branch (1,3) .done (.branch (1,0) .done .done)) .done) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (369,3098,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨27232453979848448,[6, 0, 7, 8, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6906321666074368,[0, 2, 10, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7669430147374080,[0, 8, 10, 1, 11, 6]⟩,.terminal⟩,⟨⟨11944018336101632,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨4609344173016320,[11, 6, 12, 0, 8, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11903303391231232,[6, 0, 2, 8, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1792722344281856,[0, 8, 10, 1, 11, 4]⟩,.terminal⟩] (.branch (2,0) (.branch (1,1) (.branch (1,3) .done (.branch (0,3) .done .done)) .done) .done)

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR03RL : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨27232453979848448,[6, 0, 7, 8, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6906321666074368,[0, 2, 10, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7669430147374080,[0, 8, 10, 1, 11, 6]⟩,.terminal⟩,⟨⟨11944018336101632,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨4609344173016320,[11, 6, 12, 0, 8, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11903303391231232,[6, 0, 2, 8, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1792722344281856,[0, 8, 10, 1, 11, 4]⟩,.terminal⟩] (.branch (2,0) (.branch (1,1) .done .done) .done)

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR03RRL : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨27232453979848448,[6, 0, 7, 8, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6906321666074368,[0, 2, 10, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7669430147374080,[0, 8, 10, 1, 11, 6]⟩,.terminal⟩,⟨⟨11944018336101632,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨4609344173016320,[11, 6, 12, 0, 8, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11903303391231232,[6, 0, 2, 8, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1792722344281856,[0, 8, 10, 1, 11, 4]⟩,.terminal⟩] (.branch (2,0) (.branch (1,1) (.branch (1,3) .done (.branch (0,3) .done (.branch (1,0) .done .done))) .done) .done)

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-5381801554707744,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR03RRR : native3View.lookup (369,3098,0,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3098,0,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 4 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (369,3098,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10198862975142293),(-8610882487532389,-6458161865649292),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10198862975142293),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10198862975142293),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨26453543909005312,[0, 2, 8, 10, 3, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29527378096619520,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨16076672032303104,[4, 0, 7, 8, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10198862975142293),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]

def boxR04LRL : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10198862975142293),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]

theorem exactR04LRL : native3View.lookup (369,3105,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3105,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10198862975142293),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]

theorem exactR04LRR : native3View.lookup (369,3105,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3105,1,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 0 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10198862975142293),(-7534522176590841,-6458161865649292),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨26453543909005312,[0, 2, 8, 10, 3, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29527378096619520,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨16076672032303104,[4, 0, 7, 8, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (369,3105,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR05L : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(0,3537118876014220),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR05LL : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(0,3537118876014220),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨28740174215166976,[12, 0, 7, 8, 10, 1, 5, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23376903999895808,[0, 8, 10, 1, 5, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19940515822865152,[8, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(0,3537118876014220),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR05LRL : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(0,3537118876014220),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR05LRL : native3View.lookup (369,3134,0,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3134,0,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR05LRR : native3View.lookup (369,3134,1,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3134,1,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 3 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR05RL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨28740174215166976,[12, 0, 7, 8, 10, 1, 5, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23376903999895808,[0, 8, 10, 1, 5, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19940515822865152,[8, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (369,3134,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR06L : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(0,3537118876014220),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR06RL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨28740174215166976,[12, 0, 7, 8, 10, 1, 5, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23376903999895808,[0, 8, 10, 1, 5, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19940515822865152,[8, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(10878787173485113,16318180760227669),(-4305441243766195,0),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR06RRL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(10878787173485113,13598483966856391),(-4305441243766195,0),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(13598483966856391,16318180760227669),(-4305441243766195,0),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR06RRR : native3View.lookup (369,3134,2,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3134,2,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 3 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (369,3134,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR07L : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(0,3537118876014220),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR07LL : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR07LLL : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨28740174215166976,[12, 0, 7, 8, 10, 1, 5, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23376903999895808,[0, 8, 10, 1, 5, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19940515822865152,[8, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR07LLR : native3View.lookup (369,3134,3,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3134,3,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 5 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(0,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR07LRL : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(0,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨28740174215166976,[12, 0, 7, 8, 10, 1, 5, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23376903999895808,[0, 8, 10, 1, 5, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19940515822865152,[8, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(0,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR07LRR : native3View.lookup (369,3134,4,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3134,4,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 5 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR07RL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR07RLL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨28740174215166976,[12, 0, 7, 8, 10, 1, 5, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23376903999895808,[0, 8, 10, 1, 5, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19940515822865152,[8, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR07RLR : native3View.lookup (369,3134,5,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3134,5,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR07RRL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨28740174215166976,[12, 0, 7, 8, 10, 1, 5, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23376903999895808,[0, 8, 10, 1, 5, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19940515822865152,[8, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR07RRR : native3View.lookup (369,3134,6,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3134,6,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 5 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,3134,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def boxR08L : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def boxR08RL : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,3) .done (.branch (0,0) .done (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done))))

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def boxR08RRL : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

theorem exactR08RRL : native3View.lookup (369,3136,1,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3136,1,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

theorem exactR08RRR : native3View.lookup (369,3136,2,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3136,2,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (369,3136,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def boxR09L : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def boxR09LL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def boxR09LLL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

theorem exactR09LLL : native3View.lookup (369,3136,6,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3136,6,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

theorem exactR09LLR : native3View.lookup (369,3136,7,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3136,7,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def boxR09LRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

theorem exactR09LRL : native3View.lookup (369,3136,8,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3136,8,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

theorem exactR09LRR : native3View.lookup (369,3136,9,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3136,9,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def boxR09RL : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def boxR09RLL : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

theorem exactR09RLL : native3View.lookup (369,3136,10,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3136,10,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

theorem exactR09RLR : native3View.lookup (369,3136,11,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3136,11,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def boxR09RRL : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

theorem exactR09RRR : native3View.lookup (369,3136,12,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3136,12,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (369,3136,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def boxR10LL : Box := [(66026219018932111,70742377520284405),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 11, 3, 6, 12]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(66026219018932111,70742377520284405),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def boxR10LRL : Box := [(66026219018932111,70742377520284405),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 10, 1, 11, 3, 6, 12]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(66026219018932111,70742377520284405),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

theorem exactR10LRR : native3View.lookup (369,3136,13,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3136,13,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,75458536021636699),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 11, 3, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,3136,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def boxR11L : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def boxR11RL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨64089097457294336,[12, 0, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2067696533804032,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨5900800046829568,[2, 1, 11, 5, 6, 12, 0]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,3139,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def boxR12L : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def boxR12LL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨64089097457294336,[12, 0, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2067696533804032,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨5900800046829568,[2, 1, 11, 5, 6, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def boxR12LRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨64089097457294336,[12, 0, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2067696533804032,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨5900800046829568,[2, 1, 11, 5, 6, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

theorem exactR12LRR : native3View.lookup (369,3139,0,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3139,0,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 4 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def boxR12RL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨64089097457294336,[12, 0, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2067696533804032,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨5900800046829568,[2, 1, 11, 5, 6, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def boxR12RRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨64089097457294336,[12, 0, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2067696533804032,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨5900800046829568,[2, 1, 11, 5, 6, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

theorem exactR12RRR : native3View.lookup (369,3139,1,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3139,1,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 4 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,3139,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR13L : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,1) (.branch (1,1) .done .done) .done)) .done))

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 5, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (369,3146,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR14L : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR14LL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨50596839674678784,[8, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨7395710116734464,[10, 11, 6, 12, 0, 8]⟩,.terminal⟩,⟨⟨11750997559284480,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨2314046687230208,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 0 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (369,3146,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR15L : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR15LL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR15LRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-1076360310941549,-538180155470775)]

theorem exactR15LRL : native3View.lookup (369,3149,0,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3149,0,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 3, 11, 6, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 3, 6, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (369,3149,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B072
