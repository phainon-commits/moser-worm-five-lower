import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0088
def c4366 : Cut := ⟨4366,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-15298294462713442,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-591883959731301)]⟩
def f4366 : AnnotatedLeaf := [⟨⟨18990824756316540,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17599944791396384,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16127451746868912,[0, 9, 6, 2, 7, 1, 8, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19339372743346098,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4366 : CornerProof.Search := (.branch (2,0) .done .done)
def c4379 : Cut := ⟨4379,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15298294462713442,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4379 : AnnotatedLeaf := [⟨⟨18990824756316540,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17599944791396384,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 3 6 true (.side 9 true) .terminal .terminal))⟩,⟨⟨16127451746868912,[0, 9, 6, 2, 7, 1, 8, 5, 12, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal (.cut 3 6 true (.side 9 true) .terminal .terminal))⟩,⟨⟨19339372743346098,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t4379 : CornerProof.Search := (.branch (2,0) .done .done)
def c4708 : Cut := ⟨4708,[(71355590902807024,75458536021636699),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f4708 : AnnotatedLeaf := [⟨⟨11356243014009595,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13302346697608551,[0, 6, 2, 10, 1, 11, 12]⟩,.terminal⟩,⟨⟨11446262764711308,[0, 6, 2, 7, 10, 1, 11, 12]⟩,.terminal⟩,⟨⟨35952741561598480,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4708 : CornerProof.Search := (.branch (2,1) .done .done)
def c4739 : Cut := ⟨4739,[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f4739 : AnnotatedLeaf := [⟨⟨2889123364274460,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨17303992057349277,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨29153219706398985,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22711258909905211,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t4739 : CornerProof.Search := (.branch (2,1) .done .done)
def c4784 : Cut := ⟨4784,[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-1076360310941549)]⟩
def f4784 : AnnotatedLeaf := [⟨⟨9297514977664161,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨458206242094245,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨6943598600472875,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨55358274217696653,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩]
def t4784 : CornerProof.Search := (.branch (2,3) .done .done)
def c4832 : Cut := ⟨4832,[(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f4832 : AnnotatedLeaf := [⟨⟨7527814335161849,[0, 9, 8, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨24928949108531102,[0, 2, 10, 3, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨3031089866953699,[0, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨36569740727281284,[0, 9, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t4832 : CornerProof.Search := (.branch (1,3) .done .done)
def c4854 : Cut := ⟨4854,[(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f4854 : AnnotatedLeaf := [⟨⟨9243852822692987,[0, 8, 10, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25462788658652219,[0, 2, 10, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8585221841546759,[0, 9, 8, 10, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28765730715035968,[0, 9, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t4854 : CornerProof.Search := (.branch (1,3) .done .done)
def c4877 : Cut := ⟨4877,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4877 : AnnotatedLeaf := [⟨⟨18614518075751068,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15145009414371502,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨8611167115028838,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29686899432776527,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t4877 : CornerProof.Search := (.branch (2,1) .done .done)
def cuts : List Cut := [c4366,c4379,c4708,c4739,c4784,c4832,c4854,c4877]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4366,t4366,c4366.box),(f4379,t4379,c4379.box),(f4708,t4708,c4708.box),(f4739,t4739,c4739.box),(f4784,t4784,c4784.box),(f4832,t4832,c4832.box),(f4854,t4854,c4854.box),(f4877,t4877,c4877.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4366 : FifthStrict.CornerKernel.rawCheck f4366 t4366 c4366.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4366 : StrictCut c4366 := physical c4366 f4366 t4366 check4366
theorem check4379 : FifthStrict.CornerKernel.rawCheck f4379 t4379 c4379.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4379 : StrictCut c4379 := physical c4379 f4379 t4379 check4379
theorem check4708 : FifthStrict.CornerKernel.rawCheck f4708 t4708 c4708.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4708 : StrictCut c4708 := physical c4708 f4708 t4708 check4708
theorem check4739 : FifthStrict.CornerKernel.rawCheck f4739 t4739 c4739.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4739 : StrictCut c4739 := physical c4739 f4739 t4739 check4739
theorem check4784 : FifthStrict.CornerKernel.rawCheck f4784 t4784 c4784.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4784 : StrictCut c4784 := physical c4784 f4784 t4784 check4784
theorem check4832 : FifthStrict.CornerKernel.rawCheck f4832 t4832 c4832.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4832 : StrictCut c4832 := physical c4832 f4832 t4832 check4832
theorem check4854 : FifthStrict.CornerKernel.rawCheck f4854 t4854 c4854.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4854 : StrictCut c4854 := physical c4854 f4854 t4854 check4854
theorem check4877 : FifthStrict.CornerKernel.rawCheck f4877 t4877 c4877.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4877 : StrictCut c4877 := physical c4877 f4877 t4877 check4877
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4366
  · exact area4379
  · exact area4708
  · exact area4739
  · exact area4784
  · exact area4832
  · exact area4854
  · exact area4877
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0088
