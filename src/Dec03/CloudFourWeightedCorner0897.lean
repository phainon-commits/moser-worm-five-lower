import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0897
def c29630 : Cut := ⟨29630,[(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-16318180760227671,-10878787173485114),(0,538180155470774),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f29630 : AnnotatedLeaf := [⟨⟨13464513695387541,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2092040057252629,[4, 0, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13134896103351423,[4, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨16241126404388775,[0, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14489723418798108,[9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12635294358749457,[0, 2, 10, 1, 11, 3, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t29630 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done .done) (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done))
def c29671 : Cut := ⟨29671,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(4421398595017775,5305678314021330),(0,679924198342819),(-3767261088295421,-3229080932824647),(-4759469388399738,-2719696793371279),(-4305441243766195,-3229080932824647),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f29671 : AnnotatedLeaf := [⟨⟨6958118284687230,[2, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7984842227405634,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15420632465175782,[2, 7, 1, 11, 5, 12, 0, 9]⟩,(.rotate 7 .terminal)⟩,⟨⟨21712527491712349,[2, 10, 1, 3, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12692411615989566,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7289061952957372,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t29671 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) (.branch (0,0) (.branch (1,3) (.branch (1,0) .done .done) .done) .done) .done))
def c29762 : Cut := ⟨29762,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(-6458161865649292,-2152720621883098),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29762 : AnnotatedLeaf := [⟨⟨18380850267884777,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16275764329451855,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8502591084117867,[0, 9, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11403255117695184,[0, 9, 6, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7263337737621402,[0, 6, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10231795501156847,[0, 9, 2, 10, 1, 11, 3, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩]
def t29762 : CornerProof.Search := (.branch (1,1) (.branch (0,0) (.branch (0,3) (.branch (1,0) .done (.branch (1,3) .done .done)) .done) .done) .done)
def c30020 : Cut := ⟨30020,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-7534522176590841,-6458161865649292),(-18357953355256130,-17678029156913310),(-8072702332061615,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f30020 : AnnotatedLeaf := [⟨⟨570562622058636,[4, 9, 6, 2, 10, 1, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4954384225509211,[4, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5991309288731246,[4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1722074175722943,[4, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25604497555432773,[4, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33214766170473124,[4, 0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t30020 : CornerProof.Search := (.branch (0,1) .done (.branch (0,0) .done (.branch (2,3) .done (.branch (1,1) (.branch (2,0) .done .done) .done))))
def c30517 : Cut := ⟨30517,[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(-5381801554707744,-4843621399236970),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]⟩
def f30517 : AnnotatedLeaf := [⟨⟨14015338589517685,[0, 9, 5, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨5091496496308490,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11284306416028300,[0, 9, 5, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9062847317003850,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18865673666848761,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13737931552220846,[0, 2, 1, 3, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t30517 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done (.branch (0,1) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)))
def c31234 : Cut := ⟨31234,[(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31234 : AnnotatedLeaf := [⟨⟨11159058788375335,[2, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10036175716822297,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9530919828988957,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10128075162012103,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19511868444012766,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11691496097716475,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t31234 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (1,3) (.branch (1,0) .done .done) .done)) .done))
def c31366 : Cut := ⟨31366,[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31366 : AnnotatedLeaf := [⟨⟨1138103077703832,[2, 7, 10, 1, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4611349586132174,[0, 9, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12110760194317969,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18009001629870326,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25978971530139631,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10209408019764001,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31366 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,3) (.branch (2,0) .done .done) .done)) (.branch (0,0) .done .done))
def c31445 : Cut := ⟨31445,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,10611356628042660),(4079545190056917,5439393586742556),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31445 : AnnotatedLeaf := [⟨⟨9043601607371050,[0, 9, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4781840303754599,[0, 9, 2, 7, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨9138393372422736,[0, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨7496025486529696,[0, 2, 10, 1, 11, 3, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22681589002068901,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18916144265780951,[0, 2, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t31445 : CornerProof.Search := (.branch (1,0) (.branch (0,1) (.branch (0,3) (.branch (1,3) (.branch (0,0) .done .done) .done) .done) .done) .done)
def cuts : List Cut := [c29630,c29671,c29762,c30020,c30517,c31234,c31366,c31445]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29630,t29630,c29630.box),(f29671,t29671,c29671.box),(f29762,t29762,c29762.box),(f30020,t30020,c30020.box),(f30517,t30517,c30517.box),(f31234,t31234,c31234.box),(f31366,t31366,c31366.box),(f31445,t31445,c31445.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29630 : FifthStrict.CornerKernel.rawCheck f29630 t29630 c29630.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29630 : StrictCut c29630 := physical c29630 f29630 t29630 check29630
theorem check29671 : FifthStrict.CornerKernel.rawCheck f29671 t29671 c29671.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29671 : StrictCut c29671 := physical c29671 f29671 t29671 check29671
theorem check29762 : FifthStrict.CornerKernel.rawCheck f29762 t29762 c29762.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29762 : StrictCut c29762 := physical c29762 f29762 t29762 check29762
theorem check30020 : FifthStrict.CornerKernel.rawCheck f30020 t30020 c30020.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30020 : StrictCut c30020 := physical c30020 f30020 t30020 check30020
theorem check30517 : FifthStrict.CornerKernel.rawCheck f30517 t30517 c30517.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30517 : StrictCut c30517 := physical c30517 f30517 t30517 check30517
theorem check31234 : FifthStrict.CornerKernel.rawCheck f31234 t31234 c31234.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31234 : StrictCut c31234 := physical c31234 f31234 t31234 check31234
theorem check31366 : FifthStrict.CornerKernel.rawCheck f31366 t31366 c31366.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31366 : StrictCut c31366 := physical c31366 f31366 t31366 check31366
theorem check31445 : FifthStrict.CornerKernel.rawCheck f31445 t31445 c31445.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31445 : StrictCut c31445 := physical c31445 f31445 t31445 check31445
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29630
  · exact area29671
  · exact area29762
  · exact area30020
  · exact area30517
  · exact area31234
  · exact area31366
  · exact area31445
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0897
