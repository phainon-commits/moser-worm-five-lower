import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0278
def c18571 : Cut := ⟨18571,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f18571 : AnnotatedLeaf := [⟨⟨18458912223441954,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20385908036488005,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33212773777997975,[2, 7, 10, 1, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t18571 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c18575 : Cut := ⟨18575,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18575 : AnnotatedLeaf := [⟨⟨3713830526431484,[0, 2, 7, 10, 11, 3, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨41215750227707135,[0, 9, 6, 2, 10, 1, 3, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨27128013283789316,[0, 2, 7, 10, 1, 4]⟩,.terminal⟩]
def t18575 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done .done))
def c18597 : Cut := ⟨18597,[(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-2835441825810491),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f18597 : AnnotatedLeaf := [⟨⟨15570287986551106,[0, 2, 1, 9, 5]⟩,.terminal⟩,⟨⟨3966735527830494,[2, 12, 1, 5, 11, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨52520570523546334,[7, 1, 5, 11, 0, 6]⟩,(.rotate 1 .terminal)⟩]
def t18597 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done .done))
def c18625 : Cut := ⟨18625,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f18625 : AnnotatedLeaf := [⟨⟨51314634714259286,[0, 7, 1, 5, 10]⟩,.terminal⟩,⟨⟨13777318233121978,[0, 2, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6965641090546671,[7, 12, 3, 4, 0]⟩,.terminal⟩]
def t18625 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c18798 : Cut := ⟨18798,[(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f18798 : AnnotatedLeaf := [⟨⟨33192543536414233,[8, 12, 9, 2, 6, 10, 1, 7]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16674638725179005,[8, 12, 9, 2, 6, 1, 7]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨22190411776334697,[4, 12, 9, 6, 1, 11]⟩,(.rotate 1 .terminal)⟩]
def t18798 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done .done) .done)
def c18846 : Cut := ⟨18846,[(66026219018932111,75458536021636699),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(9518938776799473,10198862975142293),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f18846 : AnnotatedLeaf := [⟨⟨2743159322450779,[0, 9, 6, 2, 7, 10, 11, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨30325825616314737,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38988609099162418,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t18846 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done .done) .done)
def c18858 : Cut := ⟨18858,[(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-1076360310941549)]⟩
def f18858 : AnnotatedLeaf := [⟨⟨24997217002523010,[0, 6, 2, 7, 1, 3, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨6238740877550206,[0, 6, 2, 7, 1, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨40821636157854719,[6, 2, 7, 1, 3, 8, 5, 0]⟩,.terminal⟩]
def t18858 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done .done) .done)
def c18871 : Cut := ⟨18871,[(4716158501352293,7074237752028440),(431528502873734856,438602740625763297),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,11649936736239913),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]⟩
def f18871 : AnnotatedLeaf := [⟨⟨21189403028227332,[2, 6, 12, 1, 4, 10, 11]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10360564521604647,[8, 11, 2, 12, 1, 9]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨40507626488095956,[8, 11, 2, 6, 12, 1, 9]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩]
def t18871 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done .done))
def cuts : List Cut := [c18571,c18575,c18597,c18625,c18798,c18846,c18858,c18871]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18571,t18571,c18571.box),(f18575,t18575,c18575.box),(f18597,t18597,c18597.box),(f18625,t18625,c18625.box),(f18798,t18798,c18798.box),(f18846,t18846,c18846.box),(f18858,t18858,c18858.box),(f18871,t18871,c18871.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18571 : FifthStrict.CornerKernel.rawCheck f18571 t18571 c18571.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18571 : StrictCut c18571 := physical c18571 f18571 t18571 check18571
theorem check18575 : FifthStrict.CornerKernel.rawCheck f18575 t18575 c18575.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18575 : StrictCut c18575 := physical c18575 f18575 t18575 check18575
theorem check18597 : FifthStrict.CornerKernel.rawCheck f18597 t18597 c18597.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18597 : StrictCut c18597 := physical c18597 f18597 t18597 check18597
theorem check18625 : FifthStrict.CornerKernel.rawCheck f18625 t18625 c18625.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18625 : StrictCut c18625 := physical c18625 f18625 t18625 check18625
theorem check18798 : FifthStrict.CornerKernel.rawCheck f18798 t18798 c18798.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18798 : StrictCut c18798 := physical c18798 f18798 t18798 check18798
theorem check18846 : FifthStrict.CornerKernel.rawCheck f18846 t18846 c18846.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18846 : StrictCut c18846 := physical c18846 f18846 t18846 check18846
theorem check18858 : FifthStrict.CornerKernel.rawCheck f18858 t18858 c18858.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18858 : StrictCut c18858 := physical c18858 f18858 t18858 check18858
theorem check18871 : FifthStrict.CornerKernel.rawCheck f18871 t18871 c18871.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18871 : StrictCut c18871 := physical c18871 f18871 t18871 check18871
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18571
  · exact area18575
  · exact area18597
  · exact area18625
  · exact area18798
  · exact area18846
  · exact area18858
  · exact area18871
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0278
