import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0346
def c26773 : Cut := ⟨26773,[(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-4759469388399738,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f26773 : AnnotatedLeaf := [⟨⟨16742129741252373,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12571709873079261,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨26022156196728342,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨16721598226867959,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26773 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c26793 : Cut := ⟨26793,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,10611356628042660),(3399620991714097,4079545190056917),(-6996342021120067,-6458161865649292),(-2039772595028460,-1359848396685640),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]⟩
def f26793 : AnnotatedLeaf := [⟨⟨2044337353538768,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3870591389915432,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨37655041368030307,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28487623926443427,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t26793 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def c26795 : Cut := ⟨26795,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f26795 : AnnotatedLeaf := [⟨⟨13814278460415754,[0, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨30590452693438650,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨24507034914353876,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨3145827969719654,[0, 2, 1, 3, 5]⟩,.terminal⟩]
def t26795 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def c26844 : Cut := ⟨26844,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-6189071787913905),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f26844 : AnnotatedLeaf := [⟨⟨8820204033605045,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29558414041250656,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26680220372839868,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6998755590232365,[0, 9, 6, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26844 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c26848 : Cut := ⟨26848,[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f26848 : AnnotatedLeaf := [⟨⟨7774797215103993,[7, 10, 3, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨4816725902262311,[0, 9, 2, 8, 3, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33636614096170870,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25829456824390759,[0, 9, 6, 7, 8, 10, 11, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 5 true (.side 7 true) .terminal .terminal) .terminal)⟩]
def t26848 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
def c26850 : Cut := ⟨26850,[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9764327850847892,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10138883224657040),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f26850 : AnnotatedLeaf := [⟨⟨882441002654462,[0, 2, 3, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19199615776191450,[0, 2, 3, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21406020384290309,[7, 10, 3, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30569516874791713,[7, 3, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩]
def t26850 : CornerProof.Search := (.branch (0,0) (.branch (2,1) .done .done) .done)
def c26867 : Cut := ⟨26867,[(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]⟩
def f26867 : AnnotatedLeaf := [⟨⟨395808400882666,[0, 9, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨51122198568312724,[0, 6, 7, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18364299233375868,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2175287835356677,[0, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t26867 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done .done) .done)
def c26941 : Cut := ⟨26941,[(56593902016227524,58951981266903670),(311266461089251372,332489174345336692),(219301370312881648,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]⟩
def f26941 : AnnotatedLeaf := [⟨⟨4236857978682398,[0, 6, 7, 1, 4, 10]⟩,(.rotate 1 .terminal)⟩,⟨⟨7598963787342117,[0, 2, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17755334309208252,[0, 6, 2, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42466437962695167,[0, 2, 1, 4, 10]⟩,.terminal⟩]
def t26941 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) .done .done))
def cuts : List Cut := [c26773,c26793,c26795,c26844,c26848,c26850,c26867,c26941]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26773,t26773,c26773.box),(f26793,t26793,c26793.box),(f26795,t26795,c26795.box),(f26844,t26844,c26844.box),(f26848,t26848,c26848.box),(f26850,t26850,c26850.box),(f26867,t26867,c26867.box),(f26941,t26941,c26941.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26773 : FifthStrict.CornerKernel.rawCheck f26773 t26773 c26773.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26773 : StrictCut c26773 := physical c26773 f26773 t26773 check26773
theorem check26793 : FifthStrict.CornerKernel.rawCheck f26793 t26793 c26793.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26793 : StrictCut c26793 := physical c26793 f26793 t26793 check26793
theorem check26795 : FifthStrict.CornerKernel.rawCheck f26795 t26795 c26795.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26795 : StrictCut c26795 := physical c26795 f26795 t26795 check26795
theorem check26844 : FifthStrict.CornerKernel.rawCheck f26844 t26844 c26844.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26844 : StrictCut c26844 := physical c26844 f26844 t26844 check26844
theorem check26848 : FifthStrict.CornerKernel.rawCheck f26848 t26848 c26848.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26848 : StrictCut c26848 := physical c26848 f26848 t26848 check26848
theorem check26850 : FifthStrict.CornerKernel.rawCheck f26850 t26850 c26850.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26850 : StrictCut c26850 := physical c26850 f26850 t26850 check26850
theorem check26867 : FifthStrict.CornerKernel.rawCheck f26867 t26867 c26867.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26867 : StrictCut c26867 := physical c26867 f26867 t26867 check26867
theorem check26941 : FifthStrict.CornerKernel.rawCheck f26941 t26941 c26941.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26941 : StrictCut c26941 := physical c26941 f26941 t26941 check26941
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26773
  · exact area26793
  · exact area26795
  · exact area26844
  · exact area26848
  · exact area26850
  · exact area26867
  · exact area26941
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0346
