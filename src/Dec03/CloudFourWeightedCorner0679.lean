import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0679
def c19882 : Cut := ⟨19882,[(0,9432317002704587),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]⟩
def f19882 : AnnotatedLeaf := [⟨⟨1029716637687263,[0, 6, 3, 11, 8, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨58273088996549397,[0, 9, 6, 3, 8, 5, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨12754788403691275,[0, 6, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t19882 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (1,1) (.branch (1,3) .done .done) .done)) .done)
def c20064 : Cut := ⟨20064,[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,14148475504056880),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,6458161865649291)]⟩
def f20064 : AnnotatedLeaf := [⟨⟨35550159134310644,[7, 0, 2, 5, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23326368329231630,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨13181066574385661,[9, 8, 10, 1, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t20064 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done)) .done)
def c20076 : Cut := ⟨20076,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,0)]⟩
def f20076 : AnnotatedLeaf := [⟨⟨12478300677179172,[5, 12, 1, 4, 0, 2]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20671125900805773,[0, 5, 12, 3, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨38908167459942989,[0, 11, 5, 1, 7, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t20076 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done (.branch (0,1) (.branch (0,0) .done .done) .done)) .done)
def c20099 : Cut := ⟨20099,[(70742377520284405,75458536021636699),(155633230544625685,162707468296654125),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f20099 : AnnotatedLeaf := [⟨⟨23000920061644140,[8, 5, 1, 3, 4, 9]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22996150785667552,[0, 8, 10, 1, 3, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨26060523190616242,[0, 8, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t20099 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) (.branch (2,1) .done .done) .done)) .done)
def c20353 : Cut := ⟨20353,[(61310060517579817,66026219018932111),(297117985585194491,339563412097365133),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-21757574346970227,-5439393586742557),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f20353 : AnnotatedLeaf := [⟨⟨16356803054171246,[0, 9, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨33283666705143468,[2, 1, 11, 4, 0, 9]⟩,.terminal⟩,⟨⟨22417124278613220,[0, 9, 2, 1, 11, 3, 4]⟩,(.rotate 2 .terminal)⟩]
def t20353 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (0,1) (.branch (0,0) .done .done) .done)) .done)
def c20566 : Cut := ⟨20566,[(61310060517579817,63668139768255964),(311266461089251372,339563412097365133),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f20566 : AnnotatedLeaf := [⟨⟨8167149301431036,[0, 9, 2, 10, 3, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨54402758815412352,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9487685921084546,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t20566 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done (.branch (0,3) .done (.branch (0,1) .done .done))) .done)
def c20920 : Cut := ⟨20920,[(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f20920 : AnnotatedLeaf := [⟨⟨41683062387959953,[0, 9, 6, 2, 7, 10, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨25901173658066482,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4473357991901500,[0, 9, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t20920 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) (.branch (2,0) (.branch (1,1) .done .done) .done) .done))
def c20935 : Cut := ⟨20935,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,21222713256085320),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,8159090380113834),(-4305441243766195,0)]⟩
def f20935 : AnnotatedLeaf := [⟨⟨1617203284359603,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3104736261987306,[0, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨67335654491581025,[0, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t20935 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (1,3) (.branch (1,0) .done .done) .done) .done) .done)
def cuts : List Cut := [c19882,c20064,c20076,c20099,c20353,c20566,c20920,c20935]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19882,t19882,c19882.box),(f20064,t20064,c20064.box),(f20076,t20076,c20076.box),(f20099,t20099,c20099.box),(f20353,t20353,c20353.box),(f20566,t20566,c20566.box),(f20920,t20920,c20920.box),(f20935,t20935,c20935.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19882 : FifthStrict.CornerKernel.rawCheck f19882 t19882 c19882.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19882 : StrictCut c19882 := physical c19882 f19882 t19882 check19882
theorem check20064 : FifthStrict.CornerKernel.rawCheck f20064 t20064 c20064.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20064 : StrictCut c20064 := physical c20064 f20064 t20064 check20064
theorem check20076 : FifthStrict.CornerKernel.rawCheck f20076 t20076 c20076.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20076 : StrictCut c20076 := physical c20076 f20076 t20076 check20076
theorem check20099 : FifthStrict.CornerKernel.rawCheck f20099 t20099 c20099.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20099 : StrictCut c20099 := physical c20099 f20099 t20099 check20099
theorem check20353 : FifthStrict.CornerKernel.rawCheck f20353 t20353 c20353.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20353 : StrictCut c20353 := physical c20353 f20353 t20353 check20353
theorem check20566 : FifthStrict.CornerKernel.rawCheck f20566 t20566 c20566.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20566 : StrictCut c20566 := physical c20566 f20566 t20566 check20566
theorem check20920 : FifthStrict.CornerKernel.rawCheck f20920 t20920 c20920.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20920 : StrictCut c20920 := physical c20920 f20920 t20920 check20920
theorem check20935 : FifthStrict.CornerKernel.rawCheck f20935 t20935 c20935.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20935 : StrictCut c20935 := physical c20935 f20935 t20935 check20935
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19882
  · exact area20064
  · exact area20076
  · exact area20099
  · exact area20353
  · exact area20566
  · exact area20920
  · exact area20935
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0679
