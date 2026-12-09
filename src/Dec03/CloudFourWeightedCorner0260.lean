import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0260
def c6263 : Cut := ⟨6263,[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6263 : AnnotatedLeaf := [⟨⟨923197787531072,[4, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29992173159300465,[2, 7, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨41142223091096397,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t6263 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
def c6283 : Cut := ⟨6283,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-16891559609234092,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6283 : AnnotatedLeaf := [⟨⟨29736374032727780,[0, 8, 2, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2435068936633492,[9, 8, 2, 5, 1, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨39886151068566662,[0, 8, 2, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t6283 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c6308 : Cut := ⟨6308,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6308 : AnnotatedLeaf := [⟨⟨15025923734841020,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨22978904616147013,[2, 7, 10, 1, 4, 5, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨34052765686939902,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6308 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c6352 : Cut := ⟨6352,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f6352 : AnnotatedLeaf := [⟨⟨16135321284701530,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3314435819093550,[0, 9, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨52607836934132854,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩]
def t6352 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done .done))
def c6381 : Cut := ⟨6381,[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f6381 : AnnotatedLeaf := [⟨⟨16000204504853943,[2, 7, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19147710116332161,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨36909679416741831,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t6381 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done .done))
def c6421 : Cut := ⟨6421,[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8681883717241720,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6421 : AnnotatedLeaf := [⟨⟨15856868243512769,[9, 0, 2, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨42755477214642072,[9, 0, 2, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13445248579773094,[9, 0, 2, 6, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩]
def t6421 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c6445 : Cut := ⟨6445,[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6445 : AnnotatedLeaf := [⟨⟨15324611598416750,[9, 2, 1, 11, 4, 8, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24439287132565915,[9, 2, 6, 1, 11, 4, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32293695306945269,[9, 2, 10, 1, 11, 7, 4, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t6445 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c6456 : Cut := ⟨6456,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6456 : AnnotatedLeaf := [⟨⟨18818265318406545,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28716505290244898,[9, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨24522823429276491,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t6456 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def cuts : List Cut := [c6263,c6283,c6308,c6352,c6381,c6421,c6445,c6456]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6263,t6263,c6263.box),(f6283,t6283,c6283.box),(f6308,t6308,c6308.box),(f6352,t6352,c6352.box),(f6381,t6381,c6381.box),(f6421,t6421,c6421.box),(f6445,t6445,c6445.box),(f6456,t6456,c6456.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6263 : FifthStrict.CornerKernel.rawCheck f6263 t6263 c6263.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6263 : StrictCut c6263 := physical c6263 f6263 t6263 check6263
theorem check6283 : FifthStrict.CornerKernel.rawCheck f6283 t6283 c6283.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6283 : StrictCut c6283 := physical c6283 f6283 t6283 check6283
theorem check6308 : FifthStrict.CornerKernel.rawCheck f6308 t6308 c6308.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6308 : StrictCut c6308 := physical c6308 f6308 t6308 check6308
theorem check6352 : FifthStrict.CornerKernel.rawCheck f6352 t6352 c6352.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6352 : StrictCut c6352 := physical c6352 f6352 t6352 check6352
theorem check6381 : FifthStrict.CornerKernel.rawCheck f6381 t6381 c6381.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6381 : StrictCut c6381 := physical c6381 f6381 t6381 check6381
theorem check6421 : FifthStrict.CornerKernel.rawCheck f6421 t6421 c6421.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6421 : StrictCut c6421 := physical c6421 f6421 t6421 check6421
theorem check6445 : FifthStrict.CornerKernel.rawCheck f6445 t6445 c6445.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6445 : StrictCut c6445 := physical c6445 f6445 t6445 check6445
theorem check6456 : FifthStrict.CornerKernel.rawCheck f6456 t6456 c6456.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6456 : StrictCut c6456 := physical c6456 f6456 t6456 check6456
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6263
  · exact area6283
  · exact area6308
  · exact area6352
  · exact area6381
  · exact area6421
  · exact area6445
  · exact area6456
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0260
