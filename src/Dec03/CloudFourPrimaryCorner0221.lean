import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0221
def c528 : Cut := ⟨528,[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-6183982720334976,-4305441243766195)]⟩
def f528 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t528 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (1,3) (.branch (1,0) (.branch (0,0) .done (.branch (0,1) (.branch (1,1) .done .done) .done)) .done) .done)))
def c588 : Cut := ⟨588,[(9432317002704587,10611356628042660),(127336279536511924,130873398412526144),(14148475504056880,15032755223060435),(-1359848396685640,0),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(6634072467094382,8610882487532388),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]⟩
def f588 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t588 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (0,1) (.branch (2,0) (.branch (2,1) (.branch (2,3) (.branch (0,0) .done .done) .done) .done) .done) .done)))
def c610 : Cut := ⟨610,[(16506554754733027,17096074567402063),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f610 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t610 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done (.branch (0,0) (.branch (0,1) .done .done) .done)))) .done) .done)
def c678 : Cut := ⟨678,[(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,11703145504829400),(5439393586742556,10878787173485113),(4025265465476042,8610882487532388),(-2719696793371279,0),(4305441243766194,5381801554707742)]⟩
def f678 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩]
def t678 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,0) (.branch (2,0) .done (.branch (1,3) (.branch (2,1) (.branch (1,0) .done .done) .done) .done)) .done) .done))
def c691 : Cut := ⟨691,[(66026219018932111,70742377520284405),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(-13637367325463169,-8610882487532389),(5439393586742556,10878787173485113),(-14522580456700306,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]⟩
def f691 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 2, 11, 3, 1, 6]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩]
def t691 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) (.branch (1,1) (.branch (0,0) (.branch (1,0) .done (.branch (2,1) .done (.branch (0,3) .done .done))) .done) .done) .done))
def c801 : Cut := ⟨801,[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f801 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t801 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) (.branch (0,1) .done (.branch (2,3) (.branch (0,0) (.branch (2,0) (.branch (2,1) .done .done) .done) .done) .done)) .done))
def c805 : Cut := ⟨805,[(9432317002704587,11790396253380733),(155633230544625685,159170349420639905),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,3498171010560032)]⟩
def f805 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 1, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t805 : CornerProof.Search := (.branch (1,3) (.branch (1,1) .done (.branch (2,3) .done (.branch (2,1) (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done) .done))) .done)
def c855 : Cut := ⟨855,[(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2722316447202527),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f855 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t855 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done (.branch (1,1) (.branch (2,3) .done (.branch (0,1) .done .done)) .done))) .done))
def cuts : List Cut := [c528,c588,c610,c678,c691,c801,c805,c855]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f528,t528,c528.box),(f588,t588,c588.box),(f610,t610,c610.box),(f678,t678,c678.box),(f691,t691,c691.box),(f801,t801,c801.box),(f805,t805,c805.box),(f855,t855,c855.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check528 : FifthStrict.CornerKernel.rawCheck f528 t528 c528.box = true := check_of_batch batchCheckOK 0 rfl
theorem area528 : StrictCut c528 := physical c528 f528 t528 check528
theorem check588 : FifthStrict.CornerKernel.rawCheck f588 t588 c588.box = true := check_of_batch batchCheckOK 1 rfl
theorem area588 : StrictCut c588 := physical c588 f588 t588 check588
theorem check610 : FifthStrict.CornerKernel.rawCheck f610 t610 c610.box = true := check_of_batch batchCheckOK 2 rfl
theorem area610 : StrictCut c610 := physical c610 f610 t610 check610
theorem check678 : FifthStrict.CornerKernel.rawCheck f678 t678 c678.box = true := check_of_batch batchCheckOK 3 rfl
theorem area678 : StrictCut c678 := physical c678 f678 t678 check678
theorem check691 : FifthStrict.CornerKernel.rawCheck f691 t691 c691.box = true := check_of_batch batchCheckOK 4 rfl
theorem area691 : StrictCut c691 := physical c691 f691 t691 check691
theorem check801 : FifthStrict.CornerKernel.rawCheck f801 t801 c801.box = true := check_of_batch batchCheckOK 5 rfl
theorem area801 : StrictCut c801 := physical c801 f801 t801 check801
theorem check805 : FifthStrict.CornerKernel.rawCheck f805 t805 c805.box = true := check_of_batch batchCheckOK 6 rfl
theorem area805 : StrictCut c805 := physical c805 f805 t805 check805
theorem check855 : FifthStrict.CornerKernel.rawCheck f855 t855 c855.box = true := check_of_batch batchCheckOK 7 rfl
theorem area855 : StrictCut c855 := physical c855 f855 t855 check855
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area528
  · exact area588
  · exact area610
  · exact area678
  · exact area691
  · exact area801
  · exact area805
  · exact area855
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0221
