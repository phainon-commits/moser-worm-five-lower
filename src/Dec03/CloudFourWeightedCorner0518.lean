import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0518
def c8228 : Cut := ⟨8228,[(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f8228 : AnnotatedLeaf := [⟨⟨12348591183594376,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨2605138191823037,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15477491959766466,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨41626372702744055,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t8228 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c8400 : Cut := ⟨8400,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8627862859567426),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f8400 : AnnotatedLeaf := [⟨⟨3405575777242196,[9, 6, 2, 7, 1, 11, 5, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨7822191656430560,[9, 6, 2, 7, 1, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨17087498618942024,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨43742327985313154,[9, 6, 2, 1, 8, 5, 12, 0]⟩,(.rotate 1 .terminal)⟩]
def t8400 : CornerProof.Search := (.branch (1,1) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)
def c8428 : Cut := ⟨8428,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f8428 : AnnotatedLeaf := [⟨⟨20346159266176833,[0, 9, 6, 2, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4610703008729522,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10180612353825156,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36920119409196422,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t8428 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (2,3) .done .done)))
def c8520 : Cut := ⟨8520,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f8520 : AnnotatedLeaf := [⟨⟨27990192772746665,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3274809690807431,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13617955441974914,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨27174636132398924,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t8520 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (2,0) .done .done)) .done)
def c8908 : Cut := ⟨8908,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f8908 : AnnotatedLeaf := [⟨⟨14833508110282835,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨39253716121329765,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8758324358552193,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9212045447763141,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8908 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (1,1) .done .done) .done))
def c8909 : Cut := ⟨8909,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f8909 : AnnotatedLeaf := [⟨⟨14833508110282835,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨39253716121329765,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8758324358552193,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9212045447763141,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8909 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (1,1) .done .done) .done))
def c8910 : Cut := ⟨8910,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f8910 : AnnotatedLeaf := [⟨⟨14833508110282835,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨39253716121329765,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8758324358552193,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9212045447763141,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8910 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (1,1) .done .done) .done))
def c8964 : Cut := ⟨8964,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f8964 : AnnotatedLeaf := [⟨⟨13653607436181046,[2, 7, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨34516824162079536,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1538159919597117,[6, 2, 10, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22349002520070235,[0, 6, 2, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t8964 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done (.branch (0,0) .done .done)))
def cuts : List Cut := [c8228,c8400,c8428,c8520,c8908,c8909,c8910,c8964]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8228,t8228,c8228.box),(f8400,t8400,c8400.box),(f8428,t8428,c8428.box),(f8520,t8520,c8520.box),(f8908,t8908,c8908.box),(f8909,t8909,c8909.box),(f8910,t8910,c8910.box),(f8964,t8964,c8964.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8228 : FifthStrict.CornerKernel.rawCheck f8228 t8228 c8228.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8228 : StrictCut c8228 := physical c8228 f8228 t8228 check8228
theorem check8400 : FifthStrict.CornerKernel.rawCheck f8400 t8400 c8400.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8400 : StrictCut c8400 := physical c8400 f8400 t8400 check8400
theorem check8428 : FifthStrict.CornerKernel.rawCheck f8428 t8428 c8428.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8428 : StrictCut c8428 := physical c8428 f8428 t8428 check8428
theorem check8520 : FifthStrict.CornerKernel.rawCheck f8520 t8520 c8520.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8520 : StrictCut c8520 := physical c8520 f8520 t8520 check8520
theorem check8908 : FifthStrict.CornerKernel.rawCheck f8908 t8908 c8908.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8908 : StrictCut c8908 := physical c8908 f8908 t8908 check8908
theorem check8909 : FifthStrict.CornerKernel.rawCheck f8909 t8909 c8909.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8909 : StrictCut c8909 := physical c8909 f8909 t8909 check8909
theorem check8910 : FifthStrict.CornerKernel.rawCheck f8910 t8910 c8910.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8910 : StrictCut c8910 := physical c8910 f8910 t8910 check8910
theorem check8964 : FifthStrict.CornerKernel.rawCheck f8964 t8964 c8964.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8964 : StrictCut c8964 := physical c8964 f8964 t8964 check8964
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8228
  · exact area8400
  · exact area8428
  · exact area8520
  · exact area8908
  · exact area8909
  · exact area8910
  · exact area8964
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0518
