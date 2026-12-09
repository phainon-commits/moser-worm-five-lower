import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0665
def c2946 : Cut := ⟨2946,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f2946 : AnnotatedLeaf := [⟨⟨4477582368351973,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25564697912460210,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨42015313757115752,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2946 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done)) .done)
def c3226 : Cut := ⟨3226,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f3226 : AnnotatedLeaf := [⟨⟨10828189988276343,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10209375295406900,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨51020028754244692,[0, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t3226 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (0,3) (.branch (2,3) .done .done) .done) .done) .done)
def c3234 : Cut := ⟨3234,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f3234 : AnnotatedLeaf := [⟨⟨10828189988276343,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10209375295406900,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨51020028754244692,[0, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t3234 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (0,3) (.branch (2,3) .done .done) .done) .done) .done)
def c3564 : Cut := ⟨3564,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f3564 : AnnotatedLeaf := [⟨⟨30335000925936369,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18331912083044393,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23390681028947173,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t3564 : CornerProof.Search := (.branch (1,3) (.branch (2,1) .done (.branch (0,3) .done (.branch (0,1) .done .done))) .done)
def c3625 : Cut := ⟨3625,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f3625 : AnnotatedLeaf := [⟨⟨9091804453801526,[9, 6, 2, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨4852566268672866,[9, 6, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨58113223315453542,[9, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩]
def t3625 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done))
def c3657 : Cut := ⟨3657,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3657 : AnnotatedLeaf := [⟨⟨27174095844558828,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2167452652868963,[0, 9, 2, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨42716045540500144,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t3657 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) .done (.branch (1,1) (.branch (2,3) .done .done) .done)))
def c3683 : Cut := ⟨3683,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3683 : AnnotatedLeaf := [⟨⟨21508540347613791,[0, 9, 2, 10, 11, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨31272492129878399,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19276561560435744,[0, 9, 8, 5, 10, 11, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t3683 : CornerProof.Search := (.branch (2,3) (.branch (0,1) .done (.branch (1,0) .done (.branch (1,1) .done .done))) .done)
def c3690 : Cut := ⟨3690,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f3690 : AnnotatedLeaf := [⟨⟨15906167182906626,[9, 6, 2, 7, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨7456403746260787,[2, 7, 1, 11, 12, 9, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨48695023108760522,[9, 6, 2, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t3690 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (1,0) .done .done))) .done)
def cuts : List Cut := [c2946,c3226,c3234,c3564,c3625,c3657,c3683,c3690]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2946,t2946,c2946.box),(f3226,t3226,c3226.box),(f3234,t3234,c3234.box),(f3564,t3564,c3564.box),(f3625,t3625,c3625.box),(f3657,t3657,c3657.box),(f3683,t3683,c3683.box),(f3690,t3690,c3690.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2946 : FifthStrict.CornerKernel.rawCheck f2946 t2946 c2946.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2946 : StrictCut c2946 := physical c2946 f2946 t2946 check2946
theorem check3226 : FifthStrict.CornerKernel.rawCheck f3226 t3226 c3226.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3226 : StrictCut c3226 := physical c3226 f3226 t3226 check3226
theorem check3234 : FifthStrict.CornerKernel.rawCheck f3234 t3234 c3234.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3234 : StrictCut c3234 := physical c3234 f3234 t3234 check3234
theorem check3564 : FifthStrict.CornerKernel.rawCheck f3564 t3564 c3564.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3564 : StrictCut c3564 := physical c3564 f3564 t3564 check3564
theorem check3625 : FifthStrict.CornerKernel.rawCheck f3625 t3625 c3625.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3625 : StrictCut c3625 := physical c3625 f3625 t3625 check3625
theorem check3657 : FifthStrict.CornerKernel.rawCheck f3657 t3657 c3657.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3657 : StrictCut c3657 := physical c3657 f3657 t3657 check3657
theorem check3683 : FifthStrict.CornerKernel.rawCheck f3683 t3683 c3683.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3683 : StrictCut c3683 := physical c3683 f3683 t3683 check3683
theorem check3690 : FifthStrict.CornerKernel.rawCheck f3690 t3690 c3690.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3690 : StrictCut c3690 := physical c3690 f3690 t3690 check3690
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2946
  · exact area3226
  · exact area3234
  · exact area3564
  · exact area3625
  · exact area3657
  · exact area3683
  · exact area3690
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0665
