import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0495
def c26718 : Cut := ⟨26718,[(9432317002704587,14148475504056880),(311266461089251372,332489174345336692),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(10763603109415485,17221764975064777),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f26718 : AnnotatedLeaf := [⟨⟨2517953688578777,[0, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨49665222839903436,[4, 12, 0, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19874417509445721,[5, 12, 0, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t26718 : CornerProof.Search := (.branch (1,0) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)
def c26722 : Cut := ⟨26722,[(16506554754733027,18864634005409174),(311266461089251372,339563412097365133),(14148475504056880,21222713256085320),(-21757574346970227,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f26722 : AnnotatedLeaf := [⟨⟨17055824478503554,[4, 0, 9, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9241289589957870,[5, 0, 2, 1, 11]⟩,.terminal⟩,⟨⟨45760479969466510,[5, 9, 7, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t26722 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (1,3) .done .done) .done) .done)
def c26780 : Cut := ⟨26780,[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f26780 : AnnotatedLeaf := [⟨⟨44288919639908757,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9538327637886432,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18230346760132745,[2, 7, 10, 1, 3, 5, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t26780 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) (.branch (2,0) .done .done) .done))
def c26894 : Cut := ⟨26894,[(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f26894 : AnnotatedLeaf := [⟨⟨17865352366053871,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17355025208357002,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36837216463517062,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26894 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (2,3) .done .done) .done) .done)
def c26981 : Cut := ⟨26981,[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f26981 : AnnotatedLeaf := [⟨⟨8814784654015047,[0, 2, 8, 1, 5, 10]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1353633176998288,[0, 6, 2, 3, 5, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨61889176206914599,[0, 6, 7, 1, 5, 10]⟩,(.rotate 1 .terminal)⟩]
def t26981 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (1,1) .done .done)) .done)
def c26986 : Cut := ⟨26986,[(68384298269608258,70742377520284405),(311266461089251372,339563412097365133),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]⟩
def f26986 : AnnotatedLeaf := [⟨⟨4416665598928249,[0, 2, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34619941568025990,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨33020986870973695,[0, 2, 10, 3, 4]⟩,.terminal⟩]
def t26986 : CornerProof.Search := (.branch (2,0) (.branch (0,1) (.branch (0,3) .done .done) .done) .done)
def c27079 : Cut := ⟨27079,[(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(5305678314021330,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11839963420357035,-11301783264886261),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f27079 : AnnotatedLeaf := [⟨⟨1240990872500754,[6, 2, 7, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨60687956802867138,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10128646362560042,[4, 0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 3 7 true (.side 7 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t27079 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c27148 : Cut := ⟨27148,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f27148 : AnnotatedLeaf := [⟨⟨1424630803827918,[9, 6, 2, 10, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨5528053610734793,[0, 9, 6, 2, 7, 1, 8, 12]⟩,.terminal⟩,⟨⟨65104909623365223,[9, 6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩]
def t27148 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) (.branch (1,0) .done .done) .done))
def cuts : List Cut := [c26718,c26722,c26780,c26894,c26981,c26986,c27079,c27148]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26718,t26718,c26718.box),(f26722,t26722,c26722.box),(f26780,t26780,c26780.box),(f26894,t26894,c26894.box),(f26981,t26981,c26981.box),(f26986,t26986,c26986.box),(f27079,t27079,c27079.box),(f27148,t27148,c27148.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26718 : FifthStrict.CornerKernel.rawCheck f26718 t26718 c26718.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26718 : StrictCut c26718 := physical c26718 f26718 t26718 check26718
theorem check26722 : FifthStrict.CornerKernel.rawCheck f26722 t26722 c26722.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26722 : StrictCut c26722 := physical c26722 f26722 t26722 check26722
theorem check26780 : FifthStrict.CornerKernel.rawCheck f26780 t26780 c26780.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26780 : StrictCut c26780 := physical c26780 f26780 t26780 check26780
theorem check26894 : FifthStrict.CornerKernel.rawCheck f26894 t26894 c26894.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26894 : StrictCut c26894 := physical c26894 f26894 t26894 check26894
theorem check26981 : FifthStrict.CornerKernel.rawCheck f26981 t26981 c26981.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26981 : StrictCut c26981 := physical c26981 f26981 t26981 check26981
theorem check26986 : FifthStrict.CornerKernel.rawCheck f26986 t26986 c26986.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26986 : StrictCut c26986 := physical c26986 f26986 t26986 check26986
theorem check27079 : FifthStrict.CornerKernel.rawCheck f27079 t27079 c27079.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27079 : StrictCut c27079 := physical c27079 f27079 t27079 check27079
theorem check27148 : FifthStrict.CornerKernel.rawCheck f27148 t27148 c27148.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27148 : StrictCut c27148 := physical c27148 f27148 t27148 check27148
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26718
  · exact area26722
  · exact area26780
  · exact area26894
  · exact area26981
  · exact area26986
  · exact area27079
  · exact area27148
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0495
