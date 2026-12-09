import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0675
def c16317 : Cut := ⟨16317,[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]⟩
def f16317 : AnnotatedLeaf := [⟨⟨16913681345747647,[4, 2, 7, 10, 1, 11, 8, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13176755067127241,[4, 6, 7, 10, 1, 11]⟩,(.rotate 5 .terminal)⟩,⟨⟨41967157625053047,[4, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t16317 : CornerProof.Search := (.branch (1,0) (.branch (1,3) (.branch (0,0) .done (.branch (0,3) .done .done)) .done) .done)
def c16319 : Cut := ⟨16319,[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]⟩
def f16319 : AnnotatedLeaf := [⟨⟨16913681345747647,[4, 2, 7, 10, 1, 11, 8, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13176755067127241,[4, 6, 7, 10, 1, 11]⟩,(.rotate 5 .terminal)⟩,⟨⟨41967157625053047,[4, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t16319 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (1,3) (.branch (0,3) .done .done) .done)) .done)
def c16361 : Cut := ⟨16361,[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f16361 : AnnotatedLeaf := [⟨⟨27785086379752444,[0, 5, 10, 3, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23934882028745381,[0, 9, 5, 1, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20337625629430110,[0, 9, 5, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t16361 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done (.branch (0,0) .done .done))) .done)
def c16550 : Cut := ⟨16550,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f16550 : AnnotatedLeaf := [⟨⟨20650884757874447,[4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨32843148768102534,[2, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18563560511950954,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t16550 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (0,0) (.branch (0,1) .done .done) .done)))
def c16578 : Cut := ⟨16578,[(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]⟩
def f16578 : AnnotatedLeaf := [⟨⟨7262564638958307,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨21560635970490580,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨43234393428479047,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t16578 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) .done (.branch (1,3) .done (.branch (2,3) .done .done))))
def c16702 : Cut := ⟨16702,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16702 : AnnotatedLeaf := [⟨⟨10050138532991809,[0, 6, 2, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19716521450625300,[2, 10, 1, 4, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨42290934054310826,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t16702 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (1,3) .done (.branch (0,0) .done .done)) .done))
def c16706 : Cut := ⟨16706,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16706 : AnnotatedLeaf := [⟨⟨10050138532991809,[0, 6, 2, 10, 1, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19716521450625300,[2, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42290934054310826,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t16706 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (0,0) (.branch (1,3) .done .done) .done) .done))
def c16949 : Cut := ⟨16949,[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12592308833371696),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f16949 : AnnotatedLeaf := [⟨⟨48504602197546419,[7, 0, 2, 5, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨20631957914702547,[4, 8, 2, 5, 1]⟩,.terminal⟩,⟨⟨2921033925678969,[2, 5, 1, 4, 0]⟩,.terminal⟩]
def t16949 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) .done (.branch (0,1) .done (.branch (0,3) .done .done))))
def cuts : List Cut := [c16317,c16319,c16361,c16550,c16578,c16702,c16706,c16949]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16317,t16317,c16317.box),(f16319,t16319,c16319.box),(f16361,t16361,c16361.box),(f16550,t16550,c16550.box),(f16578,t16578,c16578.box),(f16702,t16702,c16702.box),(f16706,t16706,c16706.box),(f16949,t16949,c16949.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16317 : FifthStrict.CornerKernel.rawCheck f16317 t16317 c16317.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16317 : StrictCut c16317 := physical c16317 f16317 t16317 check16317
theorem check16319 : FifthStrict.CornerKernel.rawCheck f16319 t16319 c16319.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16319 : StrictCut c16319 := physical c16319 f16319 t16319 check16319
theorem check16361 : FifthStrict.CornerKernel.rawCheck f16361 t16361 c16361.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16361 : StrictCut c16361 := physical c16361 f16361 t16361 check16361
theorem check16550 : FifthStrict.CornerKernel.rawCheck f16550 t16550 c16550.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16550 : StrictCut c16550 := physical c16550 f16550 t16550 check16550
theorem check16578 : FifthStrict.CornerKernel.rawCheck f16578 t16578 c16578.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16578 : StrictCut c16578 := physical c16578 f16578 t16578 check16578
theorem check16702 : FifthStrict.CornerKernel.rawCheck f16702 t16702 c16702.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16702 : StrictCut c16702 := physical c16702 f16702 t16702 check16702
theorem check16706 : FifthStrict.CornerKernel.rawCheck f16706 t16706 c16706.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16706 : StrictCut c16706 := physical c16706 f16706 t16706 check16706
theorem check16949 : FifthStrict.CornerKernel.rawCheck f16949 t16949 c16949.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16949 : StrictCut c16949 := physical c16949 f16949 t16949 check16949
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16317
  · exact area16319
  · exact area16361
  · exact area16550
  · exact area16578
  · exact area16702
  · exact area16706
  · exact area16949
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0675
