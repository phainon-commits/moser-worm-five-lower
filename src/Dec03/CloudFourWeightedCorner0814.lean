import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0814
def c13235 : Cut := ⟨13235,[(0,2358079250676146),(125567720098504814,127336279536511924),(5305678314021330,7074237752028440),(-10878787173485114,-8159090380113836),(6458161865649291,7534522176590839),(-10878787173485114,-6799241983428197),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]⟩
def f13235 : AnnotatedLeaf := [⟨⟨17740033527632644,[0, 2, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨3785652059791344,[0, 2, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨50531908450503947,[0, 2, 8, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t13235 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done (.branch (2,0) (.branch (0,0) .done .done) .done)) .done))
def c13427 : Cut := ⟨13427,[(56593902016227524,58951981266903670),(339563412097365133,367860363105478894),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-10763603109415486,-8610882487532389),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f13427 : AnnotatedLeaf := [⟨⟨40779623904855961,[2, 7, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3135254736492604,[2, 1, 4, 0, 6]⟩,.terminal⟩,⟨⟨28142715396579369,[2, 1, 8, 4, 0]⟩,.terminal⟩]
def t13427 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,2) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done))
def c15545 : Cut := ⟨15545,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f15545 : AnnotatedLeaf := [⟨⟨20345436888796603,[0, 5, 1, 3, 4]⟩,.terminal⟩,⟨⟨25157387246071645,[0, 2, 12, 1, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26554769903059686,[0, 5, 1, 3, 7]⟩,.terminal⟩]
def t15545 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done (.branch (0,3) (.branch (2,0) (.branch (0,0) .done .done) .done) .done)) .done)
def c15801 : Cut := ⟨15801,[(0,9432317002704587),(316572139403272702,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]⟩
def f15801 : AnnotatedLeaf := [⟨⟨25606835680244115,[0, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14223112626700784,[0, 7, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32227645730983035,[5, 2, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t15801 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,1) (.branch (0,1) (.branch (2,1) .done .done) .done) .done)) .done)
def c16002 : Cut := ⟨16002,[(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-1076360310941549,0)]⟩
def f16002 : AnnotatedLeaf := [⟨⟨5852669102855317,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19691746516893839,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨46513178418178779,[0, 2, 1, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩]
def t16002 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (2,3) .done (.branch (0,0) (.branch (0,1) .done .done) .done))) .done)
def c16003 : Cut := ⟨16003,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(7819128280942424,8159090380113834),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16003 : AnnotatedLeaf := [⟨⟨4482787232484521,[0, 9, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43282956860153691,[0, 9, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24291849945289723,[0, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t16003 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (0,3) (.branch (0,0) (.branch (2,1) .done .done) .done) .done)) .done)
def c16434 : Cut := ⟨16434,[(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]⟩
def f16434 : AnnotatedLeaf := [⟨⟨29167525012312959,[0, 9, 8, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20867783973244612,[0, 9, 5, 10, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22022285052370364,[0, 9, 8, 5, 10, 11, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t16434 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done) .done))
def c16437 : Cut := ⟨16437,[(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17179872851618947,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]⟩
def f16437 : AnnotatedLeaf := [⟨⟨29167525012312959,[0, 9, 8, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20867783973244612,[0, 9, 5, 10, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22022285052370364,[0, 9, 8, 5, 10, 11, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t16437 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done) .done))
def cuts : List Cut := [c13235,c13427,c15545,c15801,c16002,c16003,c16434,c16437]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13235,t13235,c13235.box),(f13427,t13427,c13427.box),(f15545,t15545,c15545.box),(f15801,t15801,c15801.box),(f16002,t16002,c16002.box),(f16003,t16003,c16003.box),(f16434,t16434,c16434.box),(f16437,t16437,c16437.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13235 : FifthStrict.CornerKernel.rawCheck f13235 t13235 c13235.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13235 : StrictCut c13235 := physical c13235 f13235 t13235 check13235
theorem check13427 : FifthStrict.CornerKernel.rawCheck f13427 t13427 c13427.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13427 : StrictCut c13427 := physical c13427 f13427 t13427 check13427
theorem check15545 : FifthStrict.CornerKernel.rawCheck f15545 t15545 c15545.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15545 : StrictCut c15545 := physical c15545 f15545 t15545 check15545
theorem check15801 : FifthStrict.CornerKernel.rawCheck f15801 t15801 c15801.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15801 : StrictCut c15801 := physical c15801 f15801 t15801 check15801
theorem check16002 : FifthStrict.CornerKernel.rawCheck f16002 t16002 c16002.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16002 : StrictCut c16002 := physical c16002 f16002 t16002 check16002
theorem check16003 : FifthStrict.CornerKernel.rawCheck f16003 t16003 c16003.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16003 : StrictCut c16003 := physical c16003 f16003 t16003 check16003
theorem check16434 : FifthStrict.CornerKernel.rawCheck f16434 t16434 c16434.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16434 : StrictCut c16434 := physical c16434 f16434 t16434 check16434
theorem check16437 : FifthStrict.CornerKernel.rawCheck f16437 t16437 c16437.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16437 : StrictCut c16437 := physical c16437 f16437 t16437 check16437
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13235
  · exact area13427
  · exact area15545
  · exact area15801
  · exact area16002
  · exact area16003
  · exact area16434
  · exact area16437
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0814
