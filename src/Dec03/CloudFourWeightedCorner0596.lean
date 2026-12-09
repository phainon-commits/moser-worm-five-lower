import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0596
def c30406 : Cut := ⟨30406,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-10763603109415486,-8610882487532389),(13598483966856391,19037877553598947),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,0)]⟩
def f30406 : AnnotatedLeaf := [⟨⟨3594278835414435,[0, 2, 7, 11, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨257159573948121,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25268186749659253,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13506112328252855,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29431856550653269,[0, 9, 6, 2, 7, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t30406 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c30510 : Cut := ⟨30510,[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f30510 : AnnotatedLeaf := [⟨⟨372237929527295,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨26212401287412992,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5452198293260690,[0, 9, 5, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14475972163724692,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨25544784364002264,[0, 9, 5, 10, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t30510 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) .done (.branch (2,3) .done .done)))
def c30521 : Cut := ⟨30521,[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-2152720621883098,0)]⟩
def f30521 : AnnotatedLeaf := [⟨⟨970039547111367,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26072531660720257,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3228513623386785,[0, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30309058678873240,[0, 9, 5, 1, 3, 7, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11477450527836285,[0, 9, 2, 10, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30521 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)
def c30555 : Cut := ⟨30555,[(58951981266903670,61310060517579817),(88427971900355503,90196531338362613),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,4079545190056917),(-2152720621883098,0)]⟩
def f30555 : AnnotatedLeaf := [⟨⟨45816740305105,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3939555911729282,[2, 5, 10, 11, 4, 0, 9]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨14928323942476138,[0, 9, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22269203152535469,[0, 8, 2, 10, 3, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨30874694290881939,[2, 5, 3, 7, 12, 0, 9]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩]
def t30555 : CornerProof.Search := (.branch (0,0) (.branch (0,1) .done (.branch (2,0) .done .done)) .done)
def c30656 : Cut := ⟨30656,[(56593902016227524,58951981266903670),(134410517288540364,141484755040568805),(0,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-3774600154248183,0),(-10878787173485114,0),(-4305441243766195,0)]⟩
def f30656 : AnnotatedLeaf := [⟨⟨9702289711443459,[4, 0, 8, 5, 1, 11, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1721271452404089,[4, 0, 8, 5, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29466265463491995,[4, 0, 2, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4314973090048152,[4, 0, 8, 1, 6]⟩,.terminal⟩,⟨⟨26852794320540239,[4, 12, 8, 5, 1, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t30656 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done .done)) .done)
def c30808 : Cut := ⟨30808,[(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(9518938776799473,10878787173485113),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f30808 : AnnotatedLeaf := [⟨⟨71864695858688,[0, 9, 2, 3, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨22243331017511339,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4446475105005800,[0, 8, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨23349065966950419,[0, 9, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨21946857252601688,[0, 9, 8, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t30808 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) (.branch (1,1) .done .done) .done))
def c30851 : Cut := ⟨30851,[(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(10878787173485113,19037877553598947),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f30851 : AnnotatedLeaf := [⟨⟨49666066274041650,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨643271112343509,[0, 9, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨223771687750647,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19135373279772115,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2389111684020012,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def t30851 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (2,3) .done .done)))
def c30955 : Cut := ⟨30955,[(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(2719696793371278,8159090380113834),(6458161865649291,12916323731298582),(0,1359848396685639),(0,2152720621883097)]⟩
def f30955 : AnnotatedLeaf := [⟨⟨23783942265938193,[0, 9, 2, 8, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12308254699197639,[0, 9, 2, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10247012778212761,[0, 9, 2, 8, 3, 1, 6, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14748587371018009,[0, 2, 8, 3, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10969796923561332,[0, 8, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t30955 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) (.branch (1,0) .done .done) .done))
def cuts : List Cut := [c30406,c30510,c30521,c30555,c30656,c30808,c30851,c30955]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30406,t30406,c30406.box),(f30510,t30510,c30510.box),(f30521,t30521,c30521.box),(f30555,t30555,c30555.box),(f30656,t30656,c30656.box),(f30808,t30808,c30808.box),(f30851,t30851,c30851.box),(f30955,t30955,c30955.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30406 : FifthStrict.CornerKernel.rawCheck f30406 t30406 c30406.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30406 : StrictCut c30406 := physical c30406 f30406 t30406 check30406
theorem check30510 : FifthStrict.CornerKernel.rawCheck f30510 t30510 c30510.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30510 : StrictCut c30510 := physical c30510 f30510 t30510 check30510
theorem check30521 : FifthStrict.CornerKernel.rawCheck f30521 t30521 c30521.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30521 : StrictCut c30521 := physical c30521 f30521 t30521 check30521
theorem check30555 : FifthStrict.CornerKernel.rawCheck f30555 t30555 c30555.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30555 : StrictCut c30555 := physical c30555 f30555 t30555 check30555
theorem check30656 : FifthStrict.CornerKernel.rawCheck f30656 t30656 c30656.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30656 : StrictCut c30656 := physical c30656 f30656 t30656 check30656
theorem check30808 : FifthStrict.CornerKernel.rawCheck f30808 t30808 c30808.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30808 : StrictCut c30808 := physical c30808 f30808 t30808 check30808
theorem check30851 : FifthStrict.CornerKernel.rawCheck f30851 t30851 c30851.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30851 : StrictCut c30851 := physical c30851 f30851 t30851 check30851
theorem check30955 : FifthStrict.CornerKernel.rawCheck f30955 t30955 c30955.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30955 : StrictCut c30955 := physical c30955 f30955 t30955 check30955
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30406
  · exact area30510
  · exact area30521
  · exact area30555
  · exact area30656
  · exact area30808
  · exact area30851
  · exact area30955
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0596
