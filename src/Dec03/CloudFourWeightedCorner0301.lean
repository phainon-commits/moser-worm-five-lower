import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0301
def c34250 : Cut := ⟨34250,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-3375012692846198,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f34250 : AnnotatedLeaf := [⟨⟨31066595954586926,[2, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4768633073965696,[2, 8, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨36222365009375312,[2, 10, 1, 6, 4, 7, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t34250 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) .done .done))
def c34394 : Cut := ⟨34394,[(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(5439393586742556,5779355685913965),(4305441243766194,5381801554707742),(-679924198342820,0),(5112711476972355,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]⟩
def f34394 : AnnotatedLeaf := [⟨⟨17300210275941595,[0, 9, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5412467182472524,[0, 9, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨49344916579513815,[0, 9, 8, 2, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t34394 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c34434 : Cut := ⟨34434,[(58362461454234633,58951981266903670),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(2719696793371278,4079545190056917),(-2152720621883098,0)]⟩
def f34434 : AnnotatedLeaf := [⟨⟨538236432451717,[0, 9, 8, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15641695060200347,[0, 7, 8, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨55877662545275870,[0, 2, 10, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t34434 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done .done) .done)
def c34513 : Cut := ⟨34513,[(11790396253380733,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(464581970072315,6547363402460724),(-10878787173485114,-5439393586742557),(0,6784874599896959)]⟩
def f34513 : AnnotatedLeaf := [⟨⟨6698371980270217,[2, 7, 10, 1, 4, 9]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨51349554184618036,[2, 7, 10, 1, 11, 8, 5, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14009667873039682,[2, 7, 1, 11, 4, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t34513 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done .done) .done)
def c34530 : Cut := ⟨34530,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,3091132433646556),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f34530 : AnnotatedLeaf := [⟨⟨18753181818607578,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3220975750532071,[4, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨50083436468788285,[4, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t34530 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def c34558 : Cut := ⟨34558,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2152720621883098,-1614540466412324),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-672725194338469,-538180155470775)]⟩
def f34558 : AnnotatedLeaf := [⟨⟨16947187656432994,[0, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16863770326726758,[0, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38246636054768182,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t34558 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c34772 : Cut := ⟨34772,[(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-5381801554707744),(10198862975142293,10878787173485113),(-10763603109415486,-8995456749216571),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f34772 : AnnotatedLeaf := [⟨⟨1649305661462237,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨45592063934262115,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24816224442203582,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t34772 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done .done))
def c34805 : Cut := ⟨34805,[(7074237752028440,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,2719696793371278),(6996342021120065,7534522176590839),(0,2719696793371278),(0,4305441243766194)]⟩
def f34805 : AnnotatedLeaf := [⟨⟨42350949239117947,[0, 9, 7, 3, 1, 5, 6]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨24888796239232565,[0, 9, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4817848559577422,[0, 7, 3, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t34805 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done .done) .done)
def cuts : List Cut := [c34250,c34394,c34434,c34513,c34530,c34558,c34772,c34805]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34250,t34250,c34250.box),(f34394,t34394,c34394.box),(f34434,t34434,c34434.box),(f34513,t34513,c34513.box),(f34530,t34530,c34530.box),(f34558,t34558,c34558.box),(f34772,t34772,c34772.box),(f34805,t34805,c34805.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34250 : FifthStrict.CornerKernel.rawCheck f34250 t34250 c34250.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34250 : StrictCut c34250 := physical c34250 f34250 t34250 check34250
theorem check34394 : FifthStrict.CornerKernel.rawCheck f34394 t34394 c34394.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34394 : StrictCut c34394 := physical c34394 f34394 t34394 check34394
theorem check34434 : FifthStrict.CornerKernel.rawCheck f34434 t34434 c34434.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34434 : StrictCut c34434 := physical c34434 f34434 t34434 check34434
theorem check34513 : FifthStrict.CornerKernel.rawCheck f34513 t34513 c34513.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34513 : StrictCut c34513 := physical c34513 f34513 t34513 check34513
theorem check34530 : FifthStrict.CornerKernel.rawCheck f34530 t34530 c34530.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34530 : StrictCut c34530 := physical c34530 f34530 t34530 check34530
theorem check34558 : FifthStrict.CornerKernel.rawCheck f34558 t34558 c34558.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34558 : StrictCut c34558 := physical c34558 f34558 t34558 check34558
theorem check34772 : FifthStrict.CornerKernel.rawCheck f34772 t34772 c34772.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34772 : StrictCut c34772 := physical c34772 f34772 t34772 check34772
theorem check34805 : FifthStrict.CornerKernel.rawCheck f34805 t34805 c34805.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34805 : StrictCut c34805 := physical c34805 f34805 t34805 check34805
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34250
  · exact area34394
  · exact area34434
  · exact area34513
  · exact area34530
  · exact area34558
  · exact area34772
  · exact area34805
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0301
