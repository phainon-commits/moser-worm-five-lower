import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3Exception04
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxWholeL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-11839963420357035),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleWholeL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 5, 3, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryWholeL : EfficientHigh.check ruleWholeL boxWholeL = true := by decide +kernel

theorem areaWholeL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeL boxWholeL).symm.trans geometryWholeL) hit

def boxWholeR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxWholeRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-11839963420357035,-11301783264886261),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleWholeRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 5, 3, 10]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,1) (.branch (0,1) .done .done) .done))

theorem geometryWholeRL : EfficientHigh.check ruleWholeRL boxWholeRL = true := by decide +kernel

theorem areaWholeRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRL boxWholeRL).symm.trans geometryWholeRL) hit

def boxWholeRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-11301783264886261,-10763603109415486),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxWholeRRL : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-11301783264886261,-10763603109415486),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleWholeRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 5, 3, 4, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryWholeRRL : EfficientHigh.check ruleWholeRRL boxWholeRRL = true := by decide +kernel

theorem areaWholeRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRRL boxWholeRRL).symm.trans geometryWholeRRL) hit

def boxWholeRRR : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-11301783264886261,-10763603109415486),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleWholeRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 5, 3, 10]⟩,.terminal⟩] .done

theorem geometryWholeRRR : EfficientHigh.check ruleWholeRRR boxWholeRRR = true := by decide +kernel

theorem areaWholeRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRRR boxWholeRRR).symm.trans geometryWholeRRR) hit

theorem areaWholeRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRR 0 hit with left | right
  · exact areaWholeRRL p w left
  · exact areaWholeRRR p w right

theorem areaWholeR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeR 6 hit with left | right
  · exact areaWholeRL p w left
  · exact areaWholeRR p w right

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWhole 6 hit with left | right
  · exact areaWholeL p w left
  · exact areaWholeR p w right

theorem source_Whole : native3View.lookup (225,323,1,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.Native3Exception04
