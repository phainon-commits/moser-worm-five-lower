import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0081
def c953 : Cut := ⟨953,[(66026219018932111,68384298269608258),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-4305441243766195,-249098779133474),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f953 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t953 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
def c957 : Cut := ⟨957,[(66026219018932111,70742377520284405),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5650891632443131,-5381801554707744),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f957 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t957 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) (.branch (0,0) .done .done) .done))
def c963 : Cut := ⟨963,[(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-4843621399236970,-4305441243766195),(-12238635570170754,-10878787173485114),(-4305441243766195,-4036351166030808),(-5439393586742557,-2719696793371279),(0,1076360310941548)]⟩
def f963 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t963 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,3) .done .done) .done) .done)
def c966 : Cut := ⟨966,[(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f966 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t966 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (2,3) .done .done) .done))
def c984 : Cut := ⟨984,[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,1076360310941548)]⟩
def f984 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t984 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def c989 : Cut := ⟨989,[(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-9518938776799475,-8839014578456656),(0,538180155470774),(-16318180760227671,-10959167419634421),(-4135987723322842,-1171976414774236),(-5439393586742557,0),(-3381474097303579,0)]⟩
def f989 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t989 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (2,0) .done .done)))
def c993 : Cut := ⟨993,[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(0,538180155470774),(-10878787173485114,-5439393586742557),(-3000922811094534,0),(-5439393586742557,-2719696793371279),(-3897783331831962,0)]⟩
def f993 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t993 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) (.branch (1,3) .done .done) .done))
def c1005 : Cut := ⟨1005,[(16506554754733027,17096074567402063),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(3229080932824645,4305441243766194),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]⟩
def f1005 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 7, 10, 1, 5, 9]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t1005 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) .done (.branch (2,0) .done .done)))
def cuts : List Cut := [c953,c957,c963,c966,c984,c989,c993,c1005]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f953,t953,c953.box),(f957,t957,c957.box),(f963,t963,c963.box),(f966,t966,c966.box),(f984,t984,c984.box),(f989,t989,c989.box),(f993,t993,c993.box),(f1005,t1005,c1005.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check953 : FifthStrict.CornerKernel.rawCheck f953 t953 c953.box = true := check_of_batch batchCheckOK 0 rfl
theorem area953 : StrictCut c953 := physical c953 f953 t953 check953
theorem check957 : FifthStrict.CornerKernel.rawCheck f957 t957 c957.box = true := check_of_batch batchCheckOK 1 rfl
theorem area957 : StrictCut c957 := physical c957 f957 t957 check957
theorem check963 : FifthStrict.CornerKernel.rawCheck f963 t963 c963.box = true := check_of_batch batchCheckOK 2 rfl
theorem area963 : StrictCut c963 := physical c963 f963 t963 check963
theorem check966 : FifthStrict.CornerKernel.rawCheck f966 t966 c966.box = true := check_of_batch batchCheckOK 3 rfl
theorem area966 : StrictCut c966 := physical c966 f966 t966 check966
theorem check984 : FifthStrict.CornerKernel.rawCheck f984 t984 c984.box = true := check_of_batch batchCheckOK 4 rfl
theorem area984 : StrictCut c984 := physical c984 f984 t984 check984
theorem check989 : FifthStrict.CornerKernel.rawCheck f989 t989 c989.box = true := check_of_batch batchCheckOK 5 rfl
theorem area989 : StrictCut c989 := physical c989 f989 t989 check989
theorem check993 : FifthStrict.CornerKernel.rawCheck f993 t993 c993.box = true := check_of_batch batchCheckOK 6 rfl
theorem area993 : StrictCut c993 := physical c993 f993 t993 check993
theorem check1005 : FifthStrict.CornerKernel.rawCheck f1005 t1005 c1005.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1005 : StrictCut c1005 := physical c1005 f1005 t1005 check1005
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area953
  · exact area957
  · exact area963
  · exact area966
  · exact area984
  · exact area989
  · exact area993
  · exact area1005
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0081
