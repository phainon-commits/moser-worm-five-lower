import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0472
def c34790 : Cut := ⟨34790,[(68384298269608258,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8476337448664696),(10878787173485113,12238635570170752),(-14261774119975519,-13992684042240132),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f34790 : AnnotatedLeaf := [⟨⟨50492899135222792,[0, 6, 2, 7, 10, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21564694902705143,[0, 6, 7, 10, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t34790 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,3) .done .done) .done))
def c34803 : Cut := ⟨34803,[(0,9432317002704587),(307729342213237151,309497901651244261),(205152894808824767,212227132560853208),(-16318180760227671,-13598483966856393),(4559589819089846,8610882487532388),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(0,5439393586742556),(4901435368661419,8610882487532388)]⟩
def f34803 : AnnotatedLeaf := [⟨⟨18557286619916820,[0, 2, 12, 1, 5]⟩,.terminal⟩,⟨⟨53500307418011115,[0, 2, 7, 12, 1, 4, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t34803 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) .done .done)))
def c34833 : Cut := ⟨34833,[(56593902016227524,66026219018932111),(314803579965265592,318340698841279812),(219301370312881648,226375608064910089),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f34833 : AnnotatedLeaf := [⟨⟨33725358427548131,[0, 2, 12, 3, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38332235610379804,[0, 11, 2, 12, 3, 4, 10]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩]
def t34833 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (2,3) .done .done)) .done)
def c34861 : Cut := ⟨34861,[(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(2652839157010665,3537118876014220),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f34861 : AnnotatedLeaf := [⟨⟨35560922160959307,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨36496671876968628,[2, 10, 1, 8, 4, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩]
def t34861 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done .done) .done))
def c35072 : Cut := ⟨35072,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-14958332363542032,-14618370264370623),(-8610882487532389,-8072702332061615),(-15128313413127737,-14958332363542032),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-2152720621883098,-1614540466412324)]⟩
def f35072 : AnnotatedLeaf := [⟨⟨5931900900923518,[0, 6, 2, 10, 1, 5, 4]⟩,.terminal⟩,⟨⟨66125693137004417,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t35072 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))
def c35277 : Cut := ⟨35277,[(0,2358079250676146),(374934600857507334,382008838609535774),(3537118876014220,5305678314021330),(19037877553598947,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(-1614540466412324,-1076360310941549)]⟩
def f35277 : AnnotatedLeaf := [⟨⟨24921820666925712,[0, 9, 6, 3, 1, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨47135773371002223,[0, 9, 6, 3, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t35277 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done))
def c35327 : Cut := ⟨35327,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(0,1076360310941548)]⟩
def f35327 : AnnotatedLeaf := [⟨⟨35700255174749242,[2, 7, 10, 11, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨36357338863178693,[0, 6, 2, 7, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t35327 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)
def c2680 : Cut := ⟨2680,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-13598483966856393),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f2680 : AnnotatedLeaf := [⟨⟨1703719665369602,[2, 1, 9, 8, 4, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20973182976331859,[2, 1, 9, 4, 11, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨49380691396226473,[2, 7, 1, 8, 4, 11, 0, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t2680 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (1,3) .done .done) .done) .done)
def cuts : List Cut := [c34790,c34803,c34833,c34861,c35072,c35277,c35327,c2680]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34790,t34790,c34790.box),(f34803,t34803,c34803.box),(f34833,t34833,c34833.box),(f34861,t34861,c34861.box),(f35072,t35072,c35072.box),(f35277,t35277,c35277.box),(f35327,t35327,c35327.box),(f2680,t2680,c2680.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34790 : FifthStrict.CornerKernel.rawCheck f34790 t34790 c34790.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34790 : StrictCut c34790 := physical c34790 f34790 t34790 check34790
theorem check34803 : FifthStrict.CornerKernel.rawCheck f34803 t34803 c34803.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34803 : StrictCut c34803 := physical c34803 f34803 t34803 check34803
theorem check34833 : FifthStrict.CornerKernel.rawCheck f34833 t34833 c34833.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34833 : StrictCut c34833 := physical c34833 f34833 t34833 check34833
theorem check34861 : FifthStrict.CornerKernel.rawCheck f34861 t34861 c34861.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34861 : StrictCut c34861 := physical c34861 f34861 t34861 check34861
theorem check35072 : FifthStrict.CornerKernel.rawCheck f35072 t35072 c35072.box = true := check_of_batch batchCheckOK 4 rfl
theorem area35072 : StrictCut c35072 := physical c35072 f35072 t35072 check35072
theorem check35277 : FifthStrict.CornerKernel.rawCheck f35277 t35277 c35277.box = true := check_of_batch batchCheckOK 5 rfl
theorem area35277 : StrictCut c35277 := physical c35277 f35277 t35277 check35277
theorem check35327 : FifthStrict.CornerKernel.rawCheck f35327 t35327 c35327.box = true := check_of_batch batchCheckOK 6 rfl
theorem area35327 : StrictCut c35327 := physical c35327 f35327 t35327 check35327
theorem check2680 : FifthStrict.CornerKernel.rawCheck f2680 t2680 c2680.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2680 : StrictCut c2680 := physical c2680 f2680 t2680 check2680
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34790
  · exact area34803
  · exact area34833
  · exact area34861
  · exact area35072
  · exact area35277
  · exact area35327
  · exact area2680
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0472
