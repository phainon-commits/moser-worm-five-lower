import Dec03.DirectRoute
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.MixedMoreP0609R00
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(63668139768255964,64257659580925000),(336468433080852689,336910572940354467),(5305678314021330,7074237752028440),(4419507289228326,4759469388399736),(-4843621399236970,-4305441243766195),(0,169981049585704),(-5381801554707744,-5112711476972357),(-679924198342820,0),(-1076360310941549,0)]

def boxWholeL : Box := [(63668139768255964,64257659580925000),(336468433080852689,336910572940354467),(5305678314021330,7074237752028440),(4419507289228326,4759469388399736),(-4843621399236970,-4305441243766195),(0,169981049585704),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,0)]

def boxWholeLL : Box := [(63668139768255964,63962899674590482),(336468433080852689,336910572940354467),(5305678314021330,7074237752028440),(4419507289228326,4759469388399736),(-4843621399236970,-4305441243766195),(0,169981049585704),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,0)]

def boxWholeLLL : Box := [(63668139768255964,63962899674590482),(336468433080852689,336689503010603578),(5305678314021330,7074237752028440),(4419507289228326,4759469388399736),(-4843621399236970,-4305441243766195),(0,169981049585704),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,0)]

def ruleWholeLLL : FullHigh.Rule := .corner [⟨⟨4721792206809088,[11, 5, 12, 0, 9, 2, 7, 1]⟩,.terminal⟩,⟨⟨67335801831118848,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryWholeLLL : EfficientHigh.check ruleWholeLLL boxWholeLLL = true := by decide +kernel

theorem areaWholeLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLL boxWholeLLL).symm.trans geometryWholeLLL) hit

def boxWholeLLR : Box := [(63668139768255964,63962899674590482),(336689503010603578,336910572940354467),(5305678314021330,7074237752028440),(4419507289228326,4759469388399736),(-4843621399236970,-4305441243766195),(0,169981049585704),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,0)]

def boxWholeLLRL : Box := [(63668139768255964,63962899674590482),(336689503010603578,336910572940354467),(5305678314021330,7074237752028440),(4419507289228326,4759469388399736),(-4843621399236970,-4305441243766195),(0,169981049585704),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxWholeLLRLL : Box := [(63668139768255964,63962899674590482),(336689503010603578,336910572940354467),(5305678314021330,7074237752028440),(4419507289228326,4759469388399736),(-4843621399236970,-4305441243766195),(0,84990524792852),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxWholeLLRLLL : Box := [(63668139768255964,63962899674590482),(336689503010603578,336910572940354467),(5305678314021330,7074237752028440),(4419507289228326,4589488338814031),(-4843621399236970,-4305441243766195),(0,84990524792852),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleWholeLLRLLL : FullHigh.Rule := .corner [⟨⟨4852519447251200,[11, 5, 12, 0, 9, 2, 7, 1]⟩,.terminal⟩,⟨⟨67205074590676736,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryWholeLLRLLL : EfficientHigh.check ruleWholeLLRLLL boxWholeLLRLLL = true := by decide +kernel

theorem areaWholeLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLRLLL boxWholeLLRLLL).symm.trans geometryWholeLLRLLL) hit

def boxWholeLLRLLR : Box := [(63668139768255964,63962899674590482),(336689503010603578,336910572940354467),(5305678314021330,7074237752028440),(4589488338814031,4759469388399736),(-4843621399236970,-4305441243766195),(0,84990524792852),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxWholeLLRLLRL : Box := [(63668139768255964,63962899674590482),(336689503010603578,336910572940354467),(5305678314021330,7074237752028440),(4589488338814031,4759469388399736),(-4843621399236970,-4305441243766195),(0,84990524792852),(-5381801554707744,-5314529035273898),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxWholeLLRLLRLL : Box := [(63668139768255964,63962899674590482),(336689503010603578,336910572940354467),(5305678314021330,6189958033024885),(4589488338814031,4759469388399736),(-4843621399236970,-4305441243766195),(0,84990524792852),(-5381801554707744,-5314529035273898),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxWholeLLRLLRLLL : Box := [(63668139768255964,63962899674590482),(336689503010603578,336910572940354467),(5305678314021330,6189958033024885),(4589488338814031,4759469388399736),(-4843621399236970,-4305441243766195),(0,84990524792852),(-5381801554707744,-5314529035273898),(-679924198342820,-339962099171410),(-1076360310941549,-538180155470775)]

def ruleWholeLLRLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryWholeLLRLLRLLL : EfficientHigh.check ruleWholeLLRLLRLLL boxWholeLLRLLRLLL = true := by decide +kernel

theorem areaWholeLLRLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLRLLRLLL boxWholeLLRLLRLLL).symm.trans geometryWholeLLRLLRLLL) hit

def boxWholeLLRLLRLLR : Box := [(63668139768255964,63962899674590482),(336689503010603578,336910572940354467),(5305678314021330,6189958033024885),(4589488338814031,4759469388399736),(-4843621399236970,-4305441243766195),(0,84990524792852),(-5381801554707744,-5314529035273898),(-339962099171410,0),(-1076360310941549,-538180155470775)]

def boxWholeLLRLLRLLRL : Box := [(63668139768255964,63962899674590482),(336689503010603578,336910572940354467),(5305678314021330,6189958033024885),(4589488338814031,4759469388399736),(-4843621399236970,-4574531321501583),(0,84990524792852),(-5381801554707744,-5314529035273898),(-339962099171410,0),(-1076360310941549,-538180155470775)]

def ruleWholeLLRLLRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryWholeLLRLLRLLRL : EfficientHigh.check ruleWholeLLRLLRLLRL boxWholeLLRLLRLLRL = true := by decide +kernel

theorem areaWholeLLRLLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRLLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLRLLRLLRL boxWholeLLRLLRLLRL).symm.trans geometryWholeLLRLLRLLRL) hit

def boxWholeLLRLLRLLRR : Box := [(63668139768255964,63962899674590482),(336689503010603578,336910572940354467),(5305678314021330,6189958033024885),(4589488338814031,4759469388399736),(-4574531321501583,-4305441243766195),(0,84990524792852),(-5381801554707744,-5314529035273898),(-339962099171410,0),(-1076360310941549,-538180155470775)]

def ruleWholeLLRLLRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 3, 4, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryWholeLLRLLRLLRR : EfficientHigh.check ruleWholeLLRLLRLLRR boxWholeLLRLLRLLRR = true := by decide +kernel

theorem areaWholeLLRLLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRLLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLRLLRLLRR boxWholeLLRLLRLLRR).symm.trans geometryWholeLLRLLRLLRR) hit

theorem areaWholeLLRLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRLLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLRLLRLLR 4 hit with left | right
  · exact areaWholeLLRLLRLLRL p w left
  · exact areaWholeLLRLLRLLRR p w right

theorem areaWholeLLRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLRLLRLL 7 hit with left | right
  · exact areaWholeLLRLLRLLL p w left
  · exact areaWholeLLRLLRLLR p w right

def boxWholeLLRLLRLR : Box := [(63668139768255964,63962899674590482),(336689503010603578,336910572940354467),(6189958033024885,7074237752028440),(4589488338814031,4759469388399736),(-4843621399236970,-4305441243766195),(0,84990524792852),(-5381801554707744,-5314529035273898),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleWholeLLRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryWholeLLRLLRLR : EfficientHigh.check ruleWholeLLRLLRLR boxWholeLLRLLRLR = true := by decide +kernel

theorem areaWholeLLRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLRLLRLR boxWholeLLRLLRLR).symm.trans geometryWholeLLRLLRLR) hit

theorem areaWholeLLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLRLLRL 2 hit with left | right
  · exact areaWholeLLRLLRLL p w left
  · exact areaWholeLLRLLRLR p w right

def boxWholeLLRLLRR : Box := [(63668139768255964,63962899674590482),(336689503010603578,336910572940354467),(5305678314021330,7074237752028440),(4589488338814031,4759469388399736),(-4843621399236970,-4305441243766195),(0,84990524792852),(-5314529035273898,-5247256515840051),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleWholeLLRLLRR : FullHigh.Rule := .corner [⟨⟨4852519447251200,[11, 5, 12, 0, 9, 2, 7, 1]⟩,.terminal⟩,⟨⟨67205074590676736,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryWholeLLRLLRR : EfficientHigh.check ruleWholeLLRLLRR boxWholeLLRLLRR = true := by decide +kernel

theorem areaWholeLLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLRLLRR boxWholeLLRLLRR).symm.trans geometryWholeLLRLLRR) hit

theorem areaWholeLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLRLLR 6 hit with left | right
  · exact areaWholeLLRLLRL p w left
  · exact areaWholeLLRLLRR p w right

theorem areaWholeLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLRLL 3 hit with left | right
  · exact areaWholeLLRLLL p w left
  · exact areaWholeLLRLLR p w right

def boxWholeLLRLR : Box := [(63668139768255964,63962899674590482),(336689503010603578,336910572940354467),(5305678314021330,7074237752028440),(4419507289228326,4759469388399736),(-4843621399236970,-4305441243766195),(84990524792852,169981049585704),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleWholeLLRLR : FullHigh.Rule := .corner [⟨⟨4586798265826560,[11, 5, 12, 0, 9, 2, 7, 1]⟩,.terminal⟩,⟨⟨67470795772101376,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryWholeLLRLR : EfficientHigh.check ruleWholeLLRLR boxWholeLLRLR = true := by decide +kernel

theorem areaWholeLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLRLR boxWholeLLRLR).symm.trans geometryWholeLLRLR) hit

theorem areaWholeLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLRL 5 hit with left | right
  · exact areaWholeLLRLL p w left
  · exact areaWholeLLRLR p w right

def boxWholeLLRR : Box := [(63668139768255964,63962899674590482),(336689503010603578,336910572940354467),(5305678314021330,7074237752028440),(4419507289228326,4759469388399736),(-4843621399236970,-4305441243766195),(0,169981049585704),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-538180155470775,0)]

def ruleWholeLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryWholeLLRR : EfficientHigh.check ruleWholeLLRR boxWholeLLRR = true := by decide +kernel

theorem areaWholeLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLRR boxWholeLLRR).symm.trans geometryWholeLLRR) hit

theorem areaWholeLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLR 8 hit with left | right
  · exact areaWholeLLRL p w left
  · exact areaWholeLLRR p w right

theorem areaWholeLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLL 1 hit with left | right
  · exact areaWholeLLL p w left
  · exact areaWholeLLR p w right

def boxWholeLR : Box := [(63962899674590482,64257659580925000),(336468433080852689,336910572940354467),(5305678314021330,7074237752028440),(4419507289228326,4759469388399736),(-4843621399236970,-4305441243766195),(0,169981049585704),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,0)]

def ruleWholeLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryWholeLR : EfficientHigh.check ruleWholeLR boxWholeLR = true := by decide +kernel

theorem areaWholeLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLR boxWholeLR).symm.trans geometryWholeLR) hit

theorem areaWholeL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeL 0 hit with left | right
  · exact areaWholeLL p w left
  · exact areaWholeLR p w right

def boxWholeR : Box := [(63668139768255964,64257659580925000),(336468433080852689,336910572940354467),(5305678314021330,7074237752028440),(4419507289228326,4759469388399736),(-4843621399236970,-4305441243766195),(0,169981049585704),(-5247256515840051,-5112711476972357),(-679924198342820,0),(-1076360310941549,0)]

def ruleWholeR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryWholeR : EfficientHigh.check ruleWholeR boxWholeR = true := by decide +kernel

theorem areaWholeR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeR boxWholeR).symm.trans geometryWholeR) hit

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWhole 6 hit with left | right
  · exact areaWholeL p w left
  · exact areaWholeR p w right

theorem source_Whole : tailAdaptiveView.lookup (609,1373,0,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.MixedMoreP0609R00
