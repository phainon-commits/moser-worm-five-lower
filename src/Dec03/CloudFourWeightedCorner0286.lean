import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0286
def c26374 : Cut := ⟨26374,[(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-2719696793371279,0),(9687242798473936,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f26374 : AnnotatedLeaf := [⟨⟨10411727935387367,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨17493946539757173,[0, 9, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨44151919562783395,[0, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t26374 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) .done .done))
def c26390 : Cut := ⟨26390,[(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f26390 : AnnotatedLeaf := [⟨⟨1581795550126449,[9, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨18661364807305352,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨51814433680496134,[9, 8, 5, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t26390 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done .done))
def c26500 : Cut := ⟨26500,[(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]⟩
def f26500 : AnnotatedLeaf := [⟨⟨7424600334498613,[0, 9, 8, 1, 11, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨47311069969688518,[0, 7, 8, 1, 11, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨17321923733740803,[0, 8, 1, 11, 6, 12]⟩,.terminal⟩]
def t26500 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done .done) .done)
def c26785 : Cut := ⟨26785,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,10611356628042660),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-3229080932824647,0)]⟩
def f26785 : AnnotatedLeaf := [⟨⟨22677190800020019,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨27916177301821133,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨21464225936086782,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t26785 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done .done))
def c26833 : Cut := ⟨26833,[(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-1614540466412324,-1479995427544631)]⟩
def f26833 : AnnotatedLeaf := [⟨⟨3682758138960825,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20481649952879884,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨47893185946087226,[0, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t26833 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c26895 : Cut := ⟨26895,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-3229080932824647,0)]⟩
def f26895 : AnnotatedLeaf := [⟨⟨35281145437624937,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8707988454179404,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28068460146123594,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t26895 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done .done) .done)
def c26948 : Cut := ⟨26948,[(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,10611356628042660),(3399620991714097,4079545190056917),(-4305441243766195,-3229080932824647),(0,679924198342819),(-6458161865649292,-4305441243766195),(0,4079545190056917),(-2152720621883098,0)]⟩
def f26948 : AnnotatedLeaf := [⟨⟨2014170369737196,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨36303092609350249,[0, 2, 7, 10, 1, 11, 3, 8, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨33740331058840490,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t26948 : CornerProof.Search := (.branch (0,1) (.branch (0,3) .done .done) .done)
def c26949 : Cut := ⟨26949,[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,10611356628042660),(3399620991714097,4079545190056917),(-4305441243766195,-3229080932824647),(0,679924198342819),(-6458161865649292,-4305441243766195),(0,4079545190056917),(-2152720621883098,0)]⟩
def f26949 : AnnotatedLeaf := [⟨⟨2014170369737196,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨36303092609350249,[0, 2, 7, 10, 1, 11, 3, 8, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨33740331058840490,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t26949 : CornerProof.Search := (.branch (0,1) (.branch (0,3) .done .done) .done)
def cuts : List Cut := [c26374,c26390,c26500,c26785,c26833,c26895,c26948,c26949]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26374,t26374,c26374.box),(f26390,t26390,c26390.box),(f26500,t26500,c26500.box),(f26785,t26785,c26785.box),(f26833,t26833,c26833.box),(f26895,t26895,c26895.box),(f26948,t26948,c26948.box),(f26949,t26949,c26949.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26374 : FifthStrict.CornerKernel.rawCheck f26374 t26374 c26374.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26374 : StrictCut c26374 := physical c26374 f26374 t26374 check26374
theorem check26390 : FifthStrict.CornerKernel.rawCheck f26390 t26390 c26390.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26390 : StrictCut c26390 := physical c26390 f26390 t26390 check26390
theorem check26500 : FifthStrict.CornerKernel.rawCheck f26500 t26500 c26500.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26500 : StrictCut c26500 := physical c26500 f26500 t26500 check26500
theorem check26785 : FifthStrict.CornerKernel.rawCheck f26785 t26785 c26785.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26785 : StrictCut c26785 := physical c26785 f26785 t26785 check26785
theorem check26833 : FifthStrict.CornerKernel.rawCheck f26833 t26833 c26833.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26833 : StrictCut c26833 := physical c26833 f26833 t26833 check26833
theorem check26895 : FifthStrict.CornerKernel.rawCheck f26895 t26895 c26895.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26895 : StrictCut c26895 := physical c26895 f26895 t26895 check26895
theorem check26948 : FifthStrict.CornerKernel.rawCheck f26948 t26948 c26948.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26948 : StrictCut c26948 := physical c26948 f26948 t26948 check26948
theorem check26949 : FifthStrict.CornerKernel.rawCheck f26949 t26949 c26949.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26949 : StrictCut c26949 := physical c26949 f26949 t26949 check26949
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26374
  · exact area26390
  · exact area26500
  · exact area26785
  · exact area26833
  · exact area26895
  · exact area26948
  · exact area26949
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0286
