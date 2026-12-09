import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0689
def c30573 : Cut := ⟨30573,[(61310060517579817,66026219018932111),(148558992792597245,162707468296654125),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-10878787173485114),(-16291051796648331,-9397859500817618),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f30573 : AnnotatedLeaf := [⟨⟨9964650124001151,[4, 2, 1, 11, 6]⟩,.terminal⟩,⟨⟨25982573158883457,[4, 0, 8, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36110370755043326,[4, 8, 5, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t30573 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (2,0) (.branch (2,3) .done .done) .done)) .done)
def c30694 : Cut := ⟨30694,[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(5305678314021330,7074237752028440),(-10878787173485114,-8159090380113836),(6458161865649291,7534522176590839),(-10878787173485114,-9518938776799475),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]⟩
def f30694 : AnnotatedLeaf := [⟨⟨12922693478496347,[2, 1, 11, 6, 4, 7, 12, 9, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨49289207867469454,[2, 3, 1, 11, 6, 4, 7, 12, 9, 0]⟩,(.cut 0 5 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨9845692691962133,[7, 0, 2, 5, 10, 1, 11, 4]⟩,.terminal⟩]
def t30694 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,1) (.branch (2,3) .done .done) .done) .done))
def c30702 : Cut := ⟨30702,[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f30702 : AnnotatedLeaf := [⟨⟨20710876976959955,[4, 0, 9, 8, 5, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨14006236706584378,[9, 8, 5, 1, 11, 4, 7, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨37340480354383602,[9, 2, 3, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t30702 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) (.branch (2,3) (.branch (1,1) .done .done) .done) .done))
def c30966 : Cut := ⟨30966,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-10198862975142295,-9518938776799475),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-3229080932824647,-1076360310941549),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f30966 : AnnotatedLeaf := [⟨⟨30253162996464104,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14132916392728336,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27671514648735494,[0, 9, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t30966 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (0,0) .done .done))))
def c31089 : Cut := ⟨31089,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f31089 : AnnotatedLeaf := [⟨⟨39416313794045973,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨8140517102904994,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24500763140976967,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t31089 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (2,1) .done (.branch (2,3) .done .done))))
def c31105 : Cut := ⟨31105,[(0,2358079250676146),(313035020527258482,314803579965265592),(0,10611356628042660),(-19037877553598949,-18357953355256130),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(11251158481618973,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f31105 : AnnotatedLeaf := [⟨⟨27969808832314840,[4, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28389887599963767,[4, 12, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15697897605649328,[4, 12, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t31105 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done))
def c31280 : Cut := ⟨31280,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,7074237752028440),(0,679924198342819),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31280 : AnnotatedLeaf := [⟨⟨10001619714969494,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25214973394598722,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨36841000928359719,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t31280 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done) .done)
def c31532 : Cut := ⟨31532,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-11220939688407288,-8610882487532389),(-19037877553598949,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]⟩
def f31532 : AnnotatedLeaf := [⟨⟨24873974856830092,[9, 6, 2, 7, 10, 1, 5, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24985662830552187,[4, 9, 6, 2, 1, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22197956350545656,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31532 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (0,1) (.branch (1,3) .done .done) .done)))
def cuts : List Cut := [c30573,c30694,c30702,c30966,c31089,c31105,c31280,c31532]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30573,t30573,c30573.box),(f30694,t30694,c30694.box),(f30702,t30702,c30702.box),(f30966,t30966,c30966.box),(f31089,t31089,c31089.box),(f31105,t31105,c31105.box),(f31280,t31280,c31280.box),(f31532,t31532,c31532.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30573 : FifthStrict.CornerKernel.rawCheck f30573 t30573 c30573.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30573 : StrictCut c30573 := physical c30573 f30573 t30573 check30573
theorem check30694 : FifthStrict.CornerKernel.rawCheck f30694 t30694 c30694.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30694 : StrictCut c30694 := physical c30694 f30694 t30694 check30694
theorem check30702 : FifthStrict.CornerKernel.rawCheck f30702 t30702 c30702.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30702 : StrictCut c30702 := physical c30702 f30702 t30702 check30702
theorem check30966 : FifthStrict.CornerKernel.rawCheck f30966 t30966 c30966.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30966 : StrictCut c30966 := physical c30966 f30966 t30966 check30966
theorem check31089 : FifthStrict.CornerKernel.rawCheck f31089 t31089 c31089.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31089 : StrictCut c31089 := physical c31089 f31089 t31089 check31089
theorem check31105 : FifthStrict.CornerKernel.rawCheck f31105 t31105 c31105.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31105 : StrictCut c31105 := physical c31105 f31105 t31105 check31105
theorem check31280 : FifthStrict.CornerKernel.rawCheck f31280 t31280 c31280.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31280 : StrictCut c31280 := physical c31280 f31280 t31280 check31280
theorem check31532 : FifthStrict.CornerKernel.rawCheck f31532 t31532 c31532.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31532 : StrictCut c31532 := physical c31532 f31532 t31532 check31532
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30573
  · exact area30694
  · exact area30702
  · exact area30966
  · exact area31089
  · exact area31105
  · exact area31280
  · exact area31532
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0689
