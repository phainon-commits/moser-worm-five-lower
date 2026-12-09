import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0708
def c19142 : Cut := ⟨19142,[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f19142 : AnnotatedLeaf := [⟨⟨6585837618048552,[4, 0, 2, 5, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨6003312498630896,[0, 8, 5, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35794182176520087,[0, 2, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23674261744728400,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t19142 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) (.branch (1,1) .done .done) (.branch (1,1) .done .done)))
def c19233 : Cut := ⟨19233,[(56593902016227524,66026219018932111),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(12238635570170752,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f19233 : AnnotatedLeaf := [⟨⟨792843582303827,[0, 7, 8, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21049812264423523,[8, 10, 1, 11, 6, 0, 9, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨34091427290277058,[0, 9, 7, 8, 1, 11, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨16123510900923526,[0, 9, 7, 8, 1, 11, 5, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t19233 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (1,0) .done (.branch (2,0) .done .done))) .done)
def c19273 : Cut := ⟨19273,[(62489100142917890,63668139768255964),(334257733783343802,339563412097365133),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-10198862975142295,-8159090380113836),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]⟩
def f19273 : AnnotatedLeaf := [⟨⟨2621151692456136,[2, 7, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21970301695225086,[2, 7, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29299546342035865,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18166594308210847,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t19273 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,0) .done (.branch (1,0) .done .done))) .done)
def c19323 : Cut := ⟨19323,[(0,4716158501352293),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19323 : AnnotatedLeaf := [⟨⟨21062292639710892,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11657150349921455,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22496455294135742,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16841695754159845,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t19323 : CornerProof.Search := (.branch (0,3) (.branch (1,1) .done (.branch (2,3) .done (.branch (1,0) .done .done))) .done)
def c19338 : Cut := ⟨19338,[(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def f19338 : AnnotatedLeaf := [⟨⟨10167951268259891,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8788950934477490,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28233310223347550,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24867381611843003,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t19338 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (0,1) .done (.branch (2,1) .done .done)) .done))
def c19364 : Cut := ⟨19364,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f19364 : AnnotatedLeaf := [⟨⟨8351242330909511,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8498925594869343,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨31428515628002556,[0, 6, 2, 7, 10, 1, 3, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23778910484146524,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t19364 : CornerProof.Search := (.branch (1,1) (.branch (0,0) .done (.branch (1,0) (.branch (2,0) .done .done) .done)) .done)
def c19394 : Cut := ⟨19394,[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19394 : AnnotatedLeaf := [⟨⟨11206074278814856,[4, 12, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7777696524457704,[2, 7, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14373109011486827,[4, 0, 7, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨38700714223168547,[5, 12, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t19394 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done (.branch (1,3) .done .done))) .done)
def c19442 : Cut := ⟨19442,[(56593902016227524,70742377520284405),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,14958332363542030),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f19442 : AnnotatedLeaf := [⟨⟨1399119172946760,[0, 9, 6, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26307909016624247,[0, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39999205470444499,[7, 1, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨4351360377912427,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t19442 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (2,1) (.branch (2,0) .done .done) .done)))
def cuts : List Cut := [c19142,c19233,c19273,c19323,c19338,c19364,c19394,c19442]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19142,t19142,c19142.box),(f19233,t19233,c19233.box),(f19273,t19273,c19273.box),(f19323,t19323,c19323.box),(f19338,t19338,c19338.box),(f19364,t19364,c19364.box),(f19394,t19394,c19394.box),(f19442,t19442,c19442.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19142 : FifthStrict.CornerKernel.rawCheck f19142 t19142 c19142.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19142 : StrictCut c19142 := physical c19142 f19142 t19142 check19142
theorem check19233 : FifthStrict.CornerKernel.rawCheck f19233 t19233 c19233.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19233 : StrictCut c19233 := physical c19233 f19233 t19233 check19233
theorem check19273 : FifthStrict.CornerKernel.rawCheck f19273 t19273 c19273.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19273 : StrictCut c19273 := physical c19273 f19273 t19273 check19273
theorem check19323 : FifthStrict.CornerKernel.rawCheck f19323 t19323 c19323.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19323 : StrictCut c19323 := physical c19323 f19323 t19323 check19323
theorem check19338 : FifthStrict.CornerKernel.rawCheck f19338 t19338 c19338.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19338 : StrictCut c19338 := physical c19338 f19338 t19338 check19338
theorem check19364 : FifthStrict.CornerKernel.rawCheck f19364 t19364 c19364.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19364 : StrictCut c19364 := physical c19364 f19364 t19364 check19364
theorem check19394 : FifthStrict.CornerKernel.rawCheck f19394 t19394 c19394.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19394 : StrictCut c19394 := physical c19394 f19394 t19394 check19394
theorem check19442 : FifthStrict.CornerKernel.rawCheck f19442 t19442 c19442.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19442 : StrictCut c19442 := physical c19442 f19442 t19442 check19442
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19142
  · exact area19233
  · exact area19273
  · exact area19323
  · exact area19338
  · exact area19364
  · exact area19394
  · exact area19442
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0708
