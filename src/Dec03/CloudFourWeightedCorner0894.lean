import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0894
def c20916 : Cut := ⟨20916,[(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f20916 : AnnotatedLeaf := [⟨⟨7073036016931175,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨56195051459200,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨955827844012049,[0, 6, 2, 10, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1125686760479459,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30506858575947203,[0, 9, 6, 2, 7, 10, 1, 8, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨32339989789098846,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t20916 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) (.branch (2,3) .done .done) (.branch (2,3) .done .done))))
def c20960 : Cut := ⟨20960,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,10611356628042660),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f20960 : AnnotatedLeaf := [⟨⟨11490374489672551,[0, 9, 6, 2, 7, 3, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1865333463696817,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16045157418721722,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1052608614737172,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24614399984387413,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16989720066712258,[0, 9, 6, 2, 7, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t20960 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) (.branch (0,3) .done (.branch (0,0) .done .done)) (.branch (2,3) .done .done)))
def c21361 : Cut := ⟨21361,[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(2719696793371278,8159090380113834),(-8610882487532389,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f21361 : AnnotatedLeaf := [⟨⟨24882180246353792,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨3893074868571665,[0, 9, 8, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7721919687552379,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9343289915221435,[0, 2, 10, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨11360651353493239,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14856477966735422,[0, 9, 7, 8, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t21361 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done)) .done)
def c21504 : Cut := ⟨21504,[(60131020892241743,61310060517579817),(328952055469322472,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f21504 : AnnotatedLeaf := [⟨⟨2931103037697047,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨5306735412003543,[0, 6, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨31156295512497350,[2, 7, 10, 1, 11, 8, 4, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22374836631033716,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨689647091635943,[2, 10, 1, 11, 3, 4, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨9598976353060335,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t21504 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (1,2) (.branch (0,3) .done (.branch (1,3) .done .done)) .done)) .done)
def c21560 : Cut := ⟨21560,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,1076360310941548),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f21560 : AnnotatedLeaf := [⟨⟨19246793919820330,[4, 0, 2, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10152659483715587,[9, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2209432686579519,[4, 0, 6, 2, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11093378723755328,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6789981609816802,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22565347614240366,[4, 0, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t21560 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (1,0) (.branch (0,0) .done (.branch (1,1) .done .done)) .done) .done) .done)
def c21588 : Cut := ⟨21588,[(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f21588 : AnnotatedLeaf := [⟨⟨4960876763808093,[4, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨188284619911945,[2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18984448451871341,[5, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26864663340859653,[5, 9, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7689695042507074,[2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13369625818969826,[2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t21588 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (1,3) (.branch (0,1) (.branch (0,3) .done .done) .done) .done) .done))
def c21732 : Cut := ⟨21732,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21732 : AnnotatedLeaf := [⟨⟨29421693043187002,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2374682655217076,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15836416080396258,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15767879940978963,[0, 9, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6208515520858722,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2448406797289913,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21732 : CornerProof.Search := (.branch (1,1) (.branch (1,0) (.branch (0,1) .done (.branch (0,0) .done (.branch (1,3) .done .done))) .done) .done)
def c21847 : Cut := ⟨21847,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,14148475504056880),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f21847 : AnnotatedLeaf := [⟨⟨394849746651585,[0, 6, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9833541331649141,[2, 10, 1, 4, 0, 9, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16593189000218986,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18797140049447258,[4, 0, 9, 6, 2, 1, 8]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18757463048499748,[4, 0, 9, 6, 2, 1, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7681410861461215,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t21847 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,3) (.branch (2,3) .done (.branch (2,0) .done .done)) .done) .done))
def cuts : List Cut := [c20916,c20960,c21361,c21504,c21560,c21588,c21732,c21847]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20916,t20916,c20916.box),(f20960,t20960,c20960.box),(f21361,t21361,c21361.box),(f21504,t21504,c21504.box),(f21560,t21560,c21560.box),(f21588,t21588,c21588.box),(f21732,t21732,c21732.box),(f21847,t21847,c21847.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20916 : FifthStrict.CornerKernel.rawCheck f20916 t20916 c20916.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20916 : StrictCut c20916 := physical c20916 f20916 t20916 check20916
theorem check20960 : FifthStrict.CornerKernel.rawCheck f20960 t20960 c20960.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20960 : StrictCut c20960 := physical c20960 f20960 t20960 check20960
theorem check21361 : FifthStrict.CornerKernel.rawCheck f21361 t21361 c21361.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21361 : StrictCut c21361 := physical c21361 f21361 t21361 check21361
theorem check21504 : FifthStrict.CornerKernel.rawCheck f21504 t21504 c21504.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21504 : StrictCut c21504 := physical c21504 f21504 t21504 check21504
theorem check21560 : FifthStrict.CornerKernel.rawCheck f21560 t21560 c21560.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21560 : StrictCut c21560 := physical c21560 f21560 t21560 check21560
theorem check21588 : FifthStrict.CornerKernel.rawCheck f21588 t21588 c21588.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21588 : StrictCut c21588 := physical c21588 f21588 t21588 check21588
theorem check21732 : FifthStrict.CornerKernel.rawCheck f21732 t21732 c21732.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21732 : StrictCut c21732 := physical c21732 f21732 t21732 check21732
theorem check21847 : FifthStrict.CornerKernel.rawCheck f21847 t21847 c21847.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21847 : StrictCut c21847 := physical c21847 f21847 t21847 check21847
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20916
  · exact area20960
  · exact area21361
  · exact area21504
  · exact area21560
  · exact area21588
  · exact area21732
  · exact area21847
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0894
