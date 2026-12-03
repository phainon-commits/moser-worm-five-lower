import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0992B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(353711887601422013,367860363105478894),(198078657056796327,212227132560853208),(23117422743655865,24477271140341504),(-6458161865649292,-5381801554707744),(16318180760227669,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(353711887601422013,367860363105478894),(198078657056796327,212227132560853208),(23117422743655865,24477271140341504),(-6458161865649292,-5381801554707744),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def boxR00LL : Box := [(73100456770960552,75458536021636699),(353711887601422013,367860363105478894),(198078657056796327,212227132560853208),(23117422743655865,24477271140341504),(-6458161865649292,-5381801554707744),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 12, 9, 3, 8]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(73100456770960552,75458536021636699),(353711887601422013,367860363105478894),(198078657056796327,212227132560853208),(23117422743655865,24477271140341504),(-6458161865649292,-5381801554707744),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def boxR00LRL : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(198078657056796327,212227132560853208),(23117422743655865,24477271140341504),(-6458161865649292,-5381801554707744),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

theorem exactR00LRL : native3View.lookup (992,2097,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(992,2097,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(198078657056796327,212227132560853208),(23117422743655865,24477271140341504),(-6458161865649292,-5381801554707744),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 8]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(73100456770960552,75458536021636699),(353711887601422013,367860363105478894),(198078657056796327,212227132560853208),(23117422743655865,24477271140341504),(-6458161865649292,-5381801554707744),(16318180760227669,21757574346970226),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 8, 5]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (992,2097,3,0) = some boxR00 := by native_decide
end FifthStrict.CloudMiddle.Native3P0992B006
