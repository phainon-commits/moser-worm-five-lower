import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0648
def c6423 : Cut := ⟨6423,[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6423 : AnnotatedLeaf := [⟨⟨30198628542512670,[9, 2, 6, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨41858965495415265,[9, 0, 2, 6, 1, 11, 7, 8, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩]
def t6423 : CornerProof.Search := (.branch (2,1) (.branch (1,0) (.branch (2,0) .done (.branch (1,1) .done .done)) .done) .done)
def c7635 : Cut := ⟨7635,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-6458161865649292,-5381801554707744),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f7635 : AnnotatedLeaf := [⟨⟨47356328768042988,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24701265269884947,[0, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t7635 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (2,0) (.branch (2,1) .done .done) .done) .done))
def c7783 : Cut := ⟨7783,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(11558711371827932,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,4759469388399736),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f7783 : AnnotatedLeaf := [⟨⟨26578611094795857,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨45478982943132078,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t7783 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) (.branch (0,1) (.branch (0,3) .done .done) .done) .done))
def c7991 : Cut := ⟨7991,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f7991 : AnnotatedLeaf := [⟨⟨20193874764549710,[4, 0, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨51863719273378225,[4, 0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩]
def t7991 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (2,0) .done (.branch (1,0) .done .done)) .done) .done)
def c8012 : Cut := ⟨8012,[(66026219018932111,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f8012 : AnnotatedLeaf := [⟨⟨410202986155652,[6, 2, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨71647391051772283,[0, 6, 2, 7, 1, 5, 12]⟩,.terminal⟩]
def t8012 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) .done (.branch (0,1) .done (.branch (2,1) .done .done))))
def c8088 : Cut := ⟨8088,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-53819816986928)]⟩
def f8088 : AnnotatedLeaf := [⟨⟨14689801200534798,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨57367792837393137,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8088 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (1,3) (.branch (0,1) .done .done) .done)) .done)
def c8126 : Cut := ⟨8126,[(9432317002704587,10611356628042660),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f8126 : AnnotatedLeaf := [⟨⟨69857532369395454,[7, 0, 2, 5, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2200061668532481,[7, 9, 2, 5, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩]
def t8126 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (0,1) .done (.branch (0,0) .done .done))) .done)
def c8726 : Cut := ⟨8726,[(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-16488161809813376,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f8726 : AnnotatedLeaf := [⟨⟨11282822245763901,[4, 9, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨60774771792164034,[4, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t8726 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,3) (.branch (0,3) .done .done) .done) .done))
def cuts : List Cut := [c6423,c7635,c7783,c7991,c8012,c8088,c8126,c8726]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6423,t6423,c6423.box),(f7635,t7635,c7635.box),(f7783,t7783,c7783.box),(f7991,t7991,c7991.box),(f8012,t8012,c8012.box),(f8088,t8088,c8088.box),(f8126,t8126,c8126.box),(f8726,t8726,c8726.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6423 : FifthStrict.CornerKernel.rawCheck f6423 t6423 c6423.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6423 : StrictCut c6423 := physical c6423 f6423 t6423 check6423
theorem check7635 : FifthStrict.CornerKernel.rawCheck f7635 t7635 c7635.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7635 : StrictCut c7635 := physical c7635 f7635 t7635 check7635
theorem check7783 : FifthStrict.CornerKernel.rawCheck f7783 t7783 c7783.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7783 : StrictCut c7783 := physical c7783 f7783 t7783 check7783
theorem check7991 : FifthStrict.CornerKernel.rawCheck f7991 t7991 c7991.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7991 : StrictCut c7991 := physical c7991 f7991 t7991 check7991
theorem check8012 : FifthStrict.CornerKernel.rawCheck f8012 t8012 c8012.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8012 : StrictCut c8012 := physical c8012 f8012 t8012 check8012
theorem check8088 : FifthStrict.CornerKernel.rawCheck f8088 t8088 c8088.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8088 : StrictCut c8088 := physical c8088 f8088 t8088 check8088
theorem check8126 : FifthStrict.CornerKernel.rawCheck f8126 t8126 c8126.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8126 : StrictCut c8126 := physical c8126 f8126 t8126 check8126
theorem check8726 : FifthStrict.CornerKernel.rawCheck f8726 t8726 c8726.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8726 : StrictCut c8726 := physical c8726 f8726 t8726 check8726
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6423
  · exact area7635
  · exact area7783
  · exact area7991
  · exact area8012
  · exact area8088
  · exact area8126
  · exact area8726
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0648
