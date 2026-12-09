import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0288
def c27685 : Cut := ⟨27685,[(56593902016227524,58951981266903670),(141484755040568805,162707468296654125),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f27685 : AnnotatedLeaf := [⟨⟨20540950233755605,[0, 2, 5, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7733638918462207,[0, 9, 2, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨43783004885710123,[0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t27685 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c27692 : Cut := ⟨27692,[(56593902016227524,66026219018932111),(113187804032455044,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-5439393586742557),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f27692 : AnnotatedLeaf := [⟨⟨19582928112430862,[4, 0, 9, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨27264108893994315,[4, 0, 9, 2, 10, 1, 11, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25210557031502758,[4, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t27692 : CornerProof.Search := (.branch (2,3) (.branch (0,0) .done .done) .done)
def c27693 : Cut := ⟨27693,[(60131020892241743,61310060517579817),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f27693 : AnnotatedLeaf := [⟨⟨21279154076250897,[8, 5, 1, 11, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨3126555442472442,[8, 5, 10, 1, 4, 0, 9]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨47651884519204596,[4, 0, 9, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t27693 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c27938 : Cut := ⟨27938,[(0,4716158501352293),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]⟩
def f27938 : AnnotatedLeaf := [⟨⟨35302410210086282,[0, 9, 2, 3, 6, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨4933202607511386,[0, 8, 5, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨31821981220330267,[0, 9, 2, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27938 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done .done) .done)
def c27942 : Cut := ⟨27942,[(0,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]⟩
def f27942 : AnnotatedLeaf := [⟨⟨35302410210086282,[0, 9, 2, 3, 6, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨4933202607511386,[0, 8, 5, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨31821981220330267,[0, 9, 2, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27942 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done .done) .done)
def c27944 : Cut := ⟨27944,[(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3531768944644127,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f27944 : AnnotatedLeaf := [⟨⟨29854368733107226,[0, 2, 12, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11453380204404453,[0, 2, 3, 1, 4, 7, 10]⟩,(.rotate 1 .terminal)⟩,⟨⟨30749845100416255,[0, 8, 12, 1, 4, 7]⟩,(.rotate 3 .terminal)⟩]
def t27944 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c28180 : Cut := ⟨28180,[(56593902016227524,61310060517579817),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f28180 : AnnotatedLeaf := [⟨⟨27720178844598118,[0, 7, 1, 4]⟩,.terminal⟩,⟨⟨28607360517246777,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨15730054676083040,[0, 2, 1, 3, 5]⟩,.terminal⟩]
def t28180 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c28237 : Cut := ⟨28237,[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f28237 : AnnotatedLeaf := [⟨⟨15187910833349110,[2, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30514692070595562,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26354991133983262,[2, 10, 1, 11, 4, 0, 9]⟩,(.rotate 4 .terminal)⟩]
def t28237 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done .done) .done)
def cuts : List Cut := [c27685,c27692,c27693,c27938,c27942,c27944,c28180,c28237]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27685,t27685,c27685.box),(f27692,t27692,c27692.box),(f27693,t27693,c27693.box),(f27938,t27938,c27938.box),(f27942,t27942,c27942.box),(f27944,t27944,c27944.box),(f28180,t28180,c28180.box),(f28237,t28237,c28237.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27685 : FifthStrict.CornerKernel.rawCheck f27685 t27685 c27685.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27685 : StrictCut c27685 := physical c27685 f27685 t27685 check27685
theorem check27692 : FifthStrict.CornerKernel.rawCheck f27692 t27692 c27692.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27692 : StrictCut c27692 := physical c27692 f27692 t27692 check27692
theorem check27693 : FifthStrict.CornerKernel.rawCheck f27693 t27693 c27693.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27693 : StrictCut c27693 := physical c27693 f27693 t27693 check27693
theorem check27938 : FifthStrict.CornerKernel.rawCheck f27938 t27938 c27938.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27938 : StrictCut c27938 := physical c27938 f27938 t27938 check27938
theorem check27942 : FifthStrict.CornerKernel.rawCheck f27942 t27942 c27942.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27942 : StrictCut c27942 := physical c27942 f27942 t27942 check27942
theorem check27944 : FifthStrict.CornerKernel.rawCheck f27944 t27944 c27944.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27944 : StrictCut c27944 := physical c27944 f27944 t27944 check27944
theorem check28180 : FifthStrict.CornerKernel.rawCheck f28180 t28180 c28180.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28180 : StrictCut c28180 := physical c28180 f28180 t28180 check28180
theorem check28237 : FifthStrict.CornerKernel.rawCheck f28237 t28237 c28237.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28237 : StrictCut c28237 := physical c28237 f28237 t28237 check28237
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27685
  · exact area27692
  · exact area27693
  · exact area27938
  · exact area27942
  · exact area27944
  · exact area28180
  · exact area28237
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0288
