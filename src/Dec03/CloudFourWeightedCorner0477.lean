import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0477
def c6643 : Cut := ⟨6643,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6643 : AnnotatedLeaf := [⟨⟨6047006644435433,[0, 9, 7, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨41857274057310093,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24153313336182409,[0, 9, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t6643 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done (.branch (1,1) .done .done)))
def c6657 : Cut := ⟨6657,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6657 : AnnotatedLeaf := [⟨⟨6517210037544423,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨42755674623147619,[7, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22784709377235893,[0, 9, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t6657 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done (.branch (1,1) .done .done)))
def c6715 : Cut := ⟨6715,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6715 : AnnotatedLeaf := [⟨⟨8655686674526073,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.rotate 7 .terminal)⟩,⟨⟨59977368837655050,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 1 6 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3424538525746811,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩]
def t6715 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (2,1) .done .done) .done))
def c6804 : Cut := ⟨6804,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-8159090380113836,-7479166181771017),(-7534522176590841,-6458161865649292),(-9518938776799475,-8839014578456656),(-8610882487532389,-8341792409797002),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f6804 : AnnotatedLeaf := [⟨⟨26855631543100682,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20682816236632111,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24519146258195142,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t6804 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (2,0) .done .done)) .done)
def c6818 : Cut := ⟨6818,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-7479166181771017),(-8610882487532389,-6458161865649292),(-9518938776799475,-8839014578456656),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f6818 : AnnotatedLeaf := [⟨⟨12125732465337330,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8426679074246526,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨51505182498344078,[9, 6, 2, 7, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t6818 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done (.branch (0,3) .done .done)) .done)
def c6822 : Cut := ⟨6822,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-7479166181771017),(-8610882487532389,-6458161865649292),(-9518938776799475,-8839014578456656),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f6822 : AnnotatedLeaf := [⟨⟨26855631543100682,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20682816236632111,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24519146258195142,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t6822 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)
def c6826 : Cut := ⟨6826,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-7479166181771017),(-7534522176590841,-6458161865649292),(-9518938776799475,-8839014578456656),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f6826 : AnnotatedLeaf := [⟨⟨26855631543100682,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20682816236632111,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩,⟨⟨24519146258195142,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t6826 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)
def c6865 : Cut := ⟨6865,[(0,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f6865 : AnnotatedLeaf := [⟨⟨1374839726923650,[4, 7, 12, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨47029185705843726,[4, 7, 12, 0, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨23653568605160558,[4, 7, 12, 9, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t6865 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (2,1) .done .done) .done))
def cuts : List Cut := [c6643,c6657,c6715,c6804,c6818,c6822,c6826,c6865]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6643,t6643,c6643.box),(f6657,t6657,c6657.box),(f6715,t6715,c6715.box),(f6804,t6804,c6804.box),(f6818,t6818,c6818.box),(f6822,t6822,c6822.box),(f6826,t6826,c6826.box),(f6865,t6865,c6865.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6643 : FifthStrict.CornerKernel.rawCheck f6643 t6643 c6643.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6643 : StrictCut c6643 := physical c6643 f6643 t6643 check6643
theorem check6657 : FifthStrict.CornerKernel.rawCheck f6657 t6657 c6657.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6657 : StrictCut c6657 := physical c6657 f6657 t6657 check6657
theorem check6715 : FifthStrict.CornerKernel.rawCheck f6715 t6715 c6715.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6715 : StrictCut c6715 := physical c6715 f6715 t6715 check6715
theorem check6804 : FifthStrict.CornerKernel.rawCheck f6804 t6804 c6804.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6804 : StrictCut c6804 := physical c6804 f6804 t6804 check6804
theorem check6818 : FifthStrict.CornerKernel.rawCheck f6818 t6818 c6818.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6818 : StrictCut c6818 := physical c6818 f6818 t6818 check6818
theorem check6822 : FifthStrict.CornerKernel.rawCheck f6822 t6822 c6822.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6822 : StrictCut c6822 := physical c6822 f6822 t6822 check6822
theorem check6826 : FifthStrict.CornerKernel.rawCheck f6826 t6826 c6826.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6826 : StrictCut c6826 := physical c6826 f6826 t6826 check6826
theorem check6865 : FifthStrict.CornerKernel.rawCheck f6865 t6865 c6865.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6865 : StrictCut c6865 := physical c6865 f6865 t6865 check6865
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6643
  · exact area6657
  · exact area6715
  · exact area6804
  · exact area6818
  · exact area6822
  · exact area6826
  · exact area6865
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0477
