import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0538
def c20052 : Cut := ⟨20052,[(0,2358079250676146),(125567720098504814,127336279536511924),(0,14148475504056880),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,6458161865649291)]⟩
def f20052 : AnnotatedLeaf := [⟨⟨3321476995631083,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9379315757843017,[0, 2, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨24759391800392942,[7, 0, 2, 8, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨34597409484060891,[7, 0, 2, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20052 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (1,1) .done .done) .done) .done)
def c20276 : Cut := ⟨20276,[(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f20276 : AnnotatedLeaf := [⟨⟨1394587614972903,[0, 9, 2, 3, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨8323244280688480,[0, 7, 8, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20357025263127377,[2, 10, 1, 6, 12, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨41982736879139175,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def t20276 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (1,3) .done .done)))
def c20278 : Cut := ⟨20278,[(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def f20278 : AnnotatedLeaf := [⟨⟨18945277079022024,[0, 7, 8, 10, 1, 11, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨27766573010170823,[0, 7, 8, 10, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨20802754537443928,[0, 2, 10, 1, 6]⟩,.terminal⟩,⟨⟨4542989411291160,[0, 9, 7, 8, 10, 1, 3, 4]⟩,(.rotate 4 .terminal)⟩]
def t20278 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (2,0) .done .done)))
def c20303 : Cut := ⟨20303,[(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]⟩
def f20303 : AnnotatedLeaf := [⟨⟨10784845410692335,[0, 10, 1, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨19531593941681866,[0, 8, 3, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨22584725220898583,[0, 8, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19156429464655150,[0, 2, 1, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩]
def t20303 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (0,3) .done .done)) .done)
def c20307 : Cut := ⟨20307,[(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]⟩
def f20307 : AnnotatedLeaf := [⟨⟨24859755684600749,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20146507220852227,[0, 8, 1, 11, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4441636730238166,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22609694402236793,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t20307 : CornerProof.Search := (.branch (0,1) (.branch (1,3) (.branch (2,1) .done .done) .done) .done)
def c20482 : Cut := ⟨20482,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f20482 : AnnotatedLeaf := [⟨⟨656032224017250,[0, 9, 7, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨42781863883643110,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15400834337562853,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13218863592704722,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t20482 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))
def c20495 : Cut := ⟨20495,[(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f20495 : AnnotatedLeaf := [⟨⟨1869561805184524,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22527004493943097,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14336735144986751,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 2 8 true (.side 2 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨33324292593813562,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t20495 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (0,0) .done .done) .done))
def c20552 : Cut := ⟨20552,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f20552 : AnnotatedLeaf := [⟨⟨24123671195742495,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19577142103802399,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4261133173307460,[0, 9, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨24095647565075581,[0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t20552 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (1,3) .done .done) .done) .done)
def cuts : List Cut := [c20052,c20276,c20278,c20303,c20307,c20482,c20495,c20552]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20052,t20052,c20052.box),(f20276,t20276,c20276.box),(f20278,t20278,c20278.box),(f20303,t20303,c20303.box),(f20307,t20307,c20307.box),(f20482,t20482,c20482.box),(f20495,t20495,c20495.box),(f20552,t20552,c20552.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20052 : FifthStrict.CornerKernel.rawCheck f20052 t20052 c20052.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20052 : StrictCut c20052 := physical c20052 f20052 t20052 check20052
theorem check20276 : FifthStrict.CornerKernel.rawCheck f20276 t20276 c20276.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20276 : StrictCut c20276 := physical c20276 f20276 t20276 check20276
theorem check20278 : FifthStrict.CornerKernel.rawCheck f20278 t20278 c20278.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20278 : StrictCut c20278 := physical c20278 f20278 t20278 check20278
theorem check20303 : FifthStrict.CornerKernel.rawCheck f20303 t20303 c20303.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20303 : StrictCut c20303 := physical c20303 f20303 t20303 check20303
theorem check20307 : FifthStrict.CornerKernel.rawCheck f20307 t20307 c20307.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20307 : StrictCut c20307 := physical c20307 f20307 t20307 check20307
theorem check20482 : FifthStrict.CornerKernel.rawCheck f20482 t20482 c20482.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20482 : StrictCut c20482 := physical c20482 f20482 t20482 check20482
theorem check20495 : FifthStrict.CornerKernel.rawCheck f20495 t20495 c20495.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20495 : StrictCut c20495 := physical c20495 f20495 t20495 check20495
theorem check20552 : FifthStrict.CornerKernel.rawCheck f20552 t20552 c20552.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20552 : StrictCut c20552 := physical c20552 f20552 t20552 check20552
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20052
  · exact area20276
  · exact area20278
  · exact area20303
  · exact area20307
  · exact area20482
  · exact area20495
  · exact area20552
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0538
