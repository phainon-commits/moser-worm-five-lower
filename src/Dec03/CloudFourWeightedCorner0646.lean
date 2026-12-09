import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0646
def c20213 : Cut := ⟨20213,[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20213 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t20213 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (1,1) (.branch (2,3) .done .done) .done) .done))
def c25885 : Cut := ⟨25885,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8610882487532389,-8476337448664696),(-13598483966856393,-12238635570170754),(-10494513031680099,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f25885 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩]
def t25885 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done))
def c25886 : Cut := ⟨25886,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-13598483966856393,-12918559768513574),(-8610882487532389,-8476337448664696),(-13598483966856393,-12238635570170754),(-10494513031680099,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f25886 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩]
def t25886 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done))
def c29335 : Cut := ⟨29335,[(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,5381801554707742)]⟩
def f29335 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 12, 0, 8, 1, 11, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t29335 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,3) (.branch (0,0) .done .done) .done)) .done)
def c32583 : Cut := ⟨32583,[(9432317002704587,11790396253380733),(130873398412526144,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]⟩
def f32583 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t32583 : CornerProof.Search := (.branch (1,1) (.branch (2,1) (.branch (2,3) (.branch (1,3) .done .done) .done) .done) .done)
def c34037 : Cut := ⟨34037,[(0,2358079250676146),(339563412097365133,353711887601422013),(213995691998860318,215764251436867428),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(2660915450746868,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582)]⟩
def f34037 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 6, 7, 1, 9, 8, 4, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t34037 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (1,0) (.branch (0,1) .done .done) .done) .done))
def c34802 : Cut := ⟨34802,[(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-19037877553598949,-16318180760227671),(699757780885781,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,5439393586742556),(9131966978817664,12916323731298582)]⟩
def f34802 : AnnotatedLeaf := [⟨⟨72057594037927936,[5, 0, 2, 3, 12, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t34802 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,1) .done (.branch (0,3) .done .done)) .done))
def c2692 : Cut := ⟨2692,[(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-5439393586742557),(-12916323731298583,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f2692 : AnnotatedLeaf := [⟨⟨59500794033976626,[2, 10, 1, 11, 4, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨12556800003951309,[4, 0, 9, 2, 1, 11]⟩,(.rotate 4 .terminal)⟩]
def t2692 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (0,1) (.branch (0,0) .done .done) .done)) .done)
def cuts : List Cut := [c20213,c25885,c25886,c29335,c32583,c34037,c34802,c2692]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20213,t20213,c20213.box),(f25885,t25885,c25885.box),(f25886,t25886,c25886.box),(f29335,t29335,c29335.box),(f32583,t32583,c32583.box),(f34037,t34037,c34037.box),(f34802,t34802,c34802.box),(f2692,t2692,c2692.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20213 : FifthStrict.CornerKernel.rawCheck f20213 t20213 c20213.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20213 : StrictCut c20213 := physical c20213 f20213 t20213 check20213
theorem check25885 : FifthStrict.CornerKernel.rawCheck f25885 t25885 c25885.box = true := check_of_batch batchCheckOK 1 rfl
theorem area25885 : StrictCut c25885 := physical c25885 f25885 t25885 check25885
theorem check25886 : FifthStrict.CornerKernel.rawCheck f25886 t25886 c25886.box = true := check_of_batch batchCheckOK 2 rfl
theorem area25886 : StrictCut c25886 := physical c25886 f25886 t25886 check25886
theorem check29335 : FifthStrict.CornerKernel.rawCheck f29335 t29335 c29335.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29335 : StrictCut c29335 := physical c29335 f29335 t29335 check29335
theorem check32583 : FifthStrict.CornerKernel.rawCheck f32583 t32583 c32583.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32583 : StrictCut c32583 := physical c32583 f32583 t32583 check32583
theorem check34037 : FifthStrict.CornerKernel.rawCheck f34037 t34037 c34037.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34037 : StrictCut c34037 := physical c34037 f34037 t34037 check34037
theorem check34802 : FifthStrict.CornerKernel.rawCheck f34802 t34802 c34802.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34802 : StrictCut c34802 := physical c34802 f34802 t34802 check34802
theorem check2692 : FifthStrict.CornerKernel.rawCheck f2692 t2692 c2692.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2692 : StrictCut c2692 := physical c2692 f2692 t2692 check2692
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20213
  · exact area25885
  · exact area25886
  · exact area29335
  · exact area32583
  · exact area34037
  · exact area34802
  · exact area2692
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0646
