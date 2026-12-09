import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0817
def c19111 : Cut := ⟨19111,[(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f19111 : AnnotatedLeaf := [⟨⟨26795057767824579,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14481317828395990,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨30781218441707366,[0, 9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t19111 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (2,1) (.branch (0,1) (.branch (1,3) .done .done) .done) .done)))
def c19318 : Cut := ⟨19318,[(0,4716158501352293),(314803579965265592,316572139403272702),(0,3537118876014220),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19318 : AnnotatedLeaf := [⟨⟨33547526914761176,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22423574946489089,[5, 0, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16086492176677669,[5, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t19318 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) (.branch (2,0) (.branch (2,3) .done (.branch (1,0) .done .done)) .done) .done))
def c19444 : Cut := ⟨19444,[(56593902016227524,70742377520284405),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-12378143575827809,-11839963420357035),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f19444 : AnnotatedLeaf := [⟨⟨21050234644989539,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨40851672275449804,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10155687117488592,[0, 9, 7, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t19444 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (2,0) .done (.branch (2,1) (.branch (1,3) .done .done) .done))))
def c19469 : Cut := ⟨19469,[(63668139768255964,66026219018932111),(311266461089251372,321877817717294032),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-12837690881804694,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f19469 : AnnotatedLeaf := [⟨⟨19584477710990648,[7, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25008275944713170,[2, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27464840382224117,[2, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t19469 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) (.branch (0,0) (.branch (2,1) .done (.branch (1,3) .done .done)) .done) .done))
def c19770 : Cut := ⟨19770,[(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-4654806723851564),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f19770 : AnnotatedLeaf := [⟨⟨468366434911187,[9, 6, 2, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35800942692050319,[4, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35788284910966429,[2, 7, 1, 11, 4, 9, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t19770 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) .done .done))) .done))
def c19800 : Cut := ⟨19800,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,10611356628042660),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f19800 : AnnotatedLeaf := [⟨⟨49663263233633575,[0, 6, 2, 7, 1, 3, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨21946989406229154,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨447341398065206,[0, 6, 2, 1, 3, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t19800 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (0,3) .done .done) .done) (.branch (0,3) (.branch (0,1) .done .done) .done))
def c19834 : Cut := ⟨19834,[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(2719696793371278,3399620991714097),(-10763603109415486,-8610882487532389),(0,4079545190056917),(-4305441243766195,-1076360310941549)]⟩
def f19834 : AnnotatedLeaf := [⟨⟨42300521749543136,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨429854100856112,[0, 9, 2, 7, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨29327218187528686,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t19834 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (0,1) (.branch (1,1) (.branch (2,3) .done .done) .done) .done) .done))
def c19838 : Cut := ⟨19838,[(0,9432317002704587),(378471719733521554,382008838609535774),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def f19838 : AnnotatedLeaf := [⟨⟨36767079888098969,[0, 6, 10, 3, 8, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18827383774586481,[0, 6, 10, 3, 8, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16463130375242484,[0, 6, 10, 3, 1, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩]
def t19838 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done)))
def cuts : List Cut := [c19111,c19318,c19444,c19469,c19770,c19800,c19834,c19838]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19111,t19111,c19111.box),(f19318,t19318,c19318.box),(f19444,t19444,c19444.box),(f19469,t19469,c19469.box),(f19770,t19770,c19770.box),(f19800,t19800,c19800.box),(f19834,t19834,c19834.box),(f19838,t19838,c19838.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19111 : FifthStrict.CornerKernel.rawCheck f19111 t19111 c19111.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19111 : StrictCut c19111 := physical c19111 f19111 t19111 check19111
theorem check19318 : FifthStrict.CornerKernel.rawCheck f19318 t19318 c19318.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19318 : StrictCut c19318 := physical c19318 f19318 t19318 check19318
theorem check19444 : FifthStrict.CornerKernel.rawCheck f19444 t19444 c19444.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19444 : StrictCut c19444 := physical c19444 f19444 t19444 check19444
theorem check19469 : FifthStrict.CornerKernel.rawCheck f19469 t19469 c19469.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19469 : StrictCut c19469 := physical c19469 f19469 t19469 check19469
theorem check19770 : FifthStrict.CornerKernel.rawCheck f19770 t19770 c19770.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19770 : StrictCut c19770 := physical c19770 f19770 t19770 check19770
theorem check19800 : FifthStrict.CornerKernel.rawCheck f19800 t19800 c19800.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19800 : StrictCut c19800 := physical c19800 f19800 t19800 check19800
theorem check19834 : FifthStrict.CornerKernel.rawCheck f19834 t19834 c19834.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19834 : StrictCut c19834 := physical c19834 f19834 t19834 check19834
theorem check19838 : FifthStrict.CornerKernel.rawCheck f19838 t19838 c19838.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19838 : StrictCut c19838 := physical c19838 f19838 t19838 check19838
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19111
  · exact area19318
  · exact area19444
  · exact area19469
  · exact area19770
  · exact area19800
  · exact area19834
  · exact area19838
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0817
