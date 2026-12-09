import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0201
def c16786 : Cut := ⟨16786,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f16786 : AnnotatedLeaf := [⟨⟨11998125515814643,[6, 2, 7, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨4301331366832646,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨2101694982220177,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8497530055445610,[2, 7, 10, 1, 11, 3, 5, 4, 0, 6]⟩,(.rotate 9 .terminal)⟩,⟨⟨39070547014322044,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6088365103292812,[0, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.rotate 4 .terminal)⟩]
def t16786 : CornerProof.Search := (.branch (1,0) .done .done)
def c16873 : Cut := ⟨16873,[(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(0,269090077735387)]⟩
def f16873 : AnnotatedLeaf := [⟨⟨2769542925046934,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2800720876924036,[12, 0, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨18206311031098983,[5, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨21513557090881863,[4, 0, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨11787397129063386,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨14980064984912731,[6, 2, 7, 1, 4, 0]⟩,.terminal⟩]
def t16873 : CornerProof.Search := (.branch (1,0) .done .done)
def c16878 : Cut := ⟨16878,[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(0,269090077735387)]⟩
def f16878 : AnnotatedLeaf := [⟨⟨2769542925046934,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2800720876924036,[12, 0, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨18206311031098983,[5, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨21513557090881863,[4, 0, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨11787397129063386,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨14980064984912731,[6, 2, 7, 1, 4, 0]⟩,.terminal⟩]
def t16878 : CornerProof.Search := (.branch (1,0) .done .done)
def c17213 : Cut := ⟨17213,[(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,14148475504056880),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(2039772595028458,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,0),(2152720621883097,4305441243766194)]⟩
def f17213 : AnnotatedLeaf := [⟨⟨14154449031554086,[0, 9, 8, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5707283478898931,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7318526735534510,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17079324494611280,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17891846934601795,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9906163362727332,[0, 9, 3, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t17213 : CornerProof.Search := (.branch (2,0) .done .done)
def c17394 : Cut := ⟨17394,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(4421398595017775,5305678314021330),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-9518938776799475,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f17394 : AnnotatedLeaf := [⟨⟨2950470035205155,[2, 7, 10, 1, 8, 4, 0, 9]⟩,(.rotate 6 .terminal)⟩,⟨⟨1108786086361000,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨27064537082754439,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10951554196439452,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨16661216158114428,[0, 9, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨13321030479053459,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17394 : CornerProof.Search := (.branch (2,3) .done .done)
def c17408 : Cut := ⟨17408,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549),(-8159090380113836,-2719696793371279),(-4305441243766195,-67585699751934),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f17408 : AnnotatedLeaf := [⟨⟨16352432689035252,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5394095589056929,[0, 9, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨11295994229838846,[2, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11965458061442360,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8554770662594301,[0, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18494842805960244,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t17408 : CornerProof.Search := (.branch (0,1) .done .done)
def c17490 : Cut := ⟨17490,[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f17490 : AnnotatedLeaf := [⟨⟨6517198868617347,[0, 9, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12374070880612784,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15184359634130050,[0, 6, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10716699884707475,[0, 9, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14305009036686245,[0, 9, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12960255733174032,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t17490 : CornerProof.Search := (.branch (1,3) .done .done)
def c17553 : Cut := ⟨17553,[(56593902016227524,66026219018932111),(336026293221350912,337794852659358022),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-21757574346970227,-13598483966856393),(-6458161865649292,-2152720621883098),(-8159090380113836,0),(0,4305441243766194)]⟩
def f17553 : AnnotatedLeaf := [⟨⟨226186337726858,[2, 12, 1, 8, 5, 11, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23186031769329529,[2, 7, 12, 1, 8, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22656990678510585,[2, 7, 1, 5, 11, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15068436259145593,[4, 0, 6, 2, 7, 1, 9, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7666577517498131,[4, 0, 6, 2, 1, 9, 3]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3253371475717237,[10, 0, 6, 2, 1]⟩,.terminal⟩]
def t17553 : CornerProof.Search := (.branch (0,3) .done .done)
def cuts : List Cut := [c16786,c16873,c16878,c17213,c17394,c17408,c17490,c17553]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16786,t16786,c16786.box),(f16873,t16873,c16873.box),(f16878,t16878,c16878.box),(f17213,t17213,c17213.box),(f17394,t17394,c17394.box),(f17408,t17408,c17408.box),(f17490,t17490,c17490.box),(f17553,t17553,c17553.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16786 : FifthStrict.CornerKernel.rawCheck f16786 t16786 c16786.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16786 : StrictCut c16786 := physical c16786 f16786 t16786 check16786
theorem check16873 : FifthStrict.CornerKernel.rawCheck f16873 t16873 c16873.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16873 : StrictCut c16873 := physical c16873 f16873 t16873 check16873
theorem check16878 : FifthStrict.CornerKernel.rawCheck f16878 t16878 c16878.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16878 : StrictCut c16878 := physical c16878 f16878 t16878 check16878
theorem check17213 : FifthStrict.CornerKernel.rawCheck f17213 t17213 c17213.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17213 : StrictCut c17213 := physical c17213 f17213 t17213 check17213
theorem check17394 : FifthStrict.CornerKernel.rawCheck f17394 t17394 c17394.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17394 : StrictCut c17394 := physical c17394 f17394 t17394 check17394
theorem check17408 : FifthStrict.CornerKernel.rawCheck f17408 t17408 c17408.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17408 : StrictCut c17408 := physical c17408 f17408 t17408 check17408
theorem check17490 : FifthStrict.CornerKernel.rawCheck f17490 t17490 c17490.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17490 : StrictCut c17490 := physical c17490 f17490 t17490 check17490
theorem check17553 : FifthStrict.CornerKernel.rawCheck f17553 t17553 c17553.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17553 : StrictCut c17553 := physical c17553 f17553 t17553 check17553
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16786
  · exact area16873
  · exact area16878
  · exact area17213
  · exact area17394
  · exact area17408
  · exact area17490
  · exact area17553
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0201
