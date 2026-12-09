import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0680
def c20948 : Cut := ⟨20948,[(0,4716158501352293),(424454265121706416,438602740625763297),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]⟩
def f20948 : AnnotatedLeaf := [⟨⟨28458329488048060,[4, 0, 2, 6, 9]⟩,.terminal⟩,⟨⟨4415192093187768,[0, 2, 6, 1, 4, 11]⟩,(.rotate 3 .terminal)⟩,⟨⟨39184072456692107,[0, 2, 6, 12, 1, 7, 8, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t20948 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done (.branch (2,1) .done (.branch (0,0) .done .done))) .done)
def c21017 : Cut := ⟨21017,[(61310060517579817,63668139768255964),(28296951008113761,38908307636156421),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-13811541338891945),(-15069044353181680,-10950022590375068),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f21017 : AnnotatedLeaf := [⟨⟨707895389095672,[4, 2, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨40967970895178089,[2, 10, 1, 11, 7, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30381727753654174,[5, 6, 10, 1, 11, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t21017 : CornerProof.Search := (.branch (2,0) (.branch (1,0) (.branch (0,3) .done (.branch (1,1) .done .done)) .done) .done)
def c21204 : Cut := ⟨21204,[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,28296951008113761),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]⟩
def f21204 : AnnotatedLeaf := [⟨⟨724636529918504,[9, 5, 1, 11, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14435072561579140,[0, 2, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨56897884946430290,[0, 2, 8, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t21204 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,1) .done .done)) .done))
def c21212 : Cut := ⟨21212,[(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f21212 : AnnotatedLeaf := [⟨⟨11760042036966558,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37898624210397772,[0, 8, 5, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22398927790563604,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t21212 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done (.branch (0,3) .done .done)) .done))
def c21287 : Cut := ⟨21287,[(0,9432317002704587),(113187804032455044,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,21757574346970226),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]⟩
def f21287 : AnnotatedLeaf := [⟨⟨26280160718024152,[9, 1, 4, 12]⟩,.terminal⟩,⟨⟨2865304798622817,[9, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨42912128521280965,[9, 2, 3, 1, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩]
def t21287 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)
def c21298 : Cut := ⟨21298,[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(0,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(0,5439393586742556),(0,8610882487532388)]⟩
def f21298 : AnnotatedLeaf := [⟨⟨18456700487650554,[4, 7, 0, 2, 5, 1, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨23512941148751326,[4, 7, 0, 8, 1, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨30087952401526055,[0, 2, 8, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t21298 : CornerProof.Search := (.branch (0,3) (.branch (0,0) .done (.branch (0,1) (.branch (1,0) .done .done) .done)) .done)
def c21442 : Cut := ⟨21442,[(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]⟩
def f21442 : AnnotatedLeaf := [⟨⟨6238737052258981,[0, 8, 10, 3, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18173989002626207,[0, 9, 8, 10, 3, 1, 11, 6, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨47644867983042746,[0, 9, 2, 10, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t21442 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) .done (.branch (0,3) (.branch (1,3) .done .done) .done)))
def c25973 : Cut := ⟨25973,[(56593902016227524,61310060517579817),(339563412097365133,360786125353450453),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,1359848396685639),(-2152720621883098,0)]⟩
def f25973 : AnnotatedLeaf := [⟨⟨38589287097936868,[0, 2, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7089216333499610,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26379090606491456,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t25973 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (0,3) .done (.branch (0,1) .done .done)) .done) .done)
def cuts : List Cut := [c20948,c21017,c21204,c21212,c21287,c21298,c21442,c25973]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20948,t20948,c20948.box),(f21017,t21017,c21017.box),(f21204,t21204,c21204.box),(f21212,t21212,c21212.box),(f21287,t21287,c21287.box),(f21298,t21298,c21298.box),(f21442,t21442,c21442.box),(f25973,t25973,c25973.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20948 : FifthStrict.CornerKernel.rawCheck f20948 t20948 c20948.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20948 : StrictCut c20948 := physical c20948 f20948 t20948 check20948
theorem check21017 : FifthStrict.CornerKernel.rawCheck f21017 t21017 c21017.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21017 : StrictCut c21017 := physical c21017 f21017 t21017 check21017
theorem check21204 : FifthStrict.CornerKernel.rawCheck f21204 t21204 c21204.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21204 : StrictCut c21204 := physical c21204 f21204 t21204 check21204
theorem check21212 : FifthStrict.CornerKernel.rawCheck f21212 t21212 c21212.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21212 : StrictCut c21212 := physical c21212 f21212 t21212 check21212
theorem check21287 : FifthStrict.CornerKernel.rawCheck f21287 t21287 c21287.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21287 : StrictCut c21287 := physical c21287 f21287 t21287 check21287
theorem check21298 : FifthStrict.CornerKernel.rawCheck f21298 t21298 c21298.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21298 : StrictCut c21298 := physical c21298 f21298 t21298 check21298
theorem check21442 : FifthStrict.CornerKernel.rawCheck f21442 t21442 c21442.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21442 : StrictCut c21442 := physical c21442 f21442 t21442 check21442
theorem check25973 : FifthStrict.CornerKernel.rawCheck f25973 t25973 c25973.box = true := check_of_batch batchCheckOK 7 rfl
theorem area25973 : StrictCut c25973 := physical c25973 f25973 t25973 check25973
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20948
  · exact area21017
  · exact area21204
  · exact area21212
  · exact area21287
  · exact area21298
  · exact area21442
  · exact area25973
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0680
