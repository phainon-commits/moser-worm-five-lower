import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0418
def c18451 : Cut := ⟨18451,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f18451 : AnnotatedLeaf := [⟨⟨13803421528907781,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨200744170366352,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨5976422622148574,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23697604514086610,[2, 7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9056429723563644,[2, 7, 1, 3, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19322971478854971,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18451 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def c18471 : Cut := ⟨18471,[(60720540704910780,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1529829446271345,-1359848396685640),(-1076360310941549,0)]⟩
def f18471 : AnnotatedLeaf := [⟨⟨12297711291797892,[0, 9, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨857065704766599,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7240580652410289,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30713669244441940,[2, 1, 4, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨1053401247218188,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨19895165897293025,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18471 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done .done) .done)
def c18477 : Cut := ⟨18477,[(66026219018932111,67205258644270184),(337794852659358022,339563412097365133),(0,10611356628042660),(0,2719696793371278),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f18477 : AnnotatedLeaf := [⟨⟨8218060513634624,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23341288934941093,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7233875916698422,[0, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19085539760944959,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3281304169700475,[0, 9, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨10897524742008359,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t18477 : CornerProof.Search := (.branch (0,3) (.branch (0,0) .done .done) .done)
def c18653 : Cut := ⟨18653,[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-3229080932824647,-1076360310941549)]⟩
def f18653 : AnnotatedLeaf := [⟨⟨3738226921929717,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7348407643369225,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨9699462829674046,[2, 7, 1, 11, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14779108013491119,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12512794215099564,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23979594414364261,[2, 7, 10, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t18653 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done .done))
def c18742 : Cut := ⟨18742,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f18742 : AnnotatedLeaf := [⟨⟨16811631668602558,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9171673955724294,[2, 1, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨19018674925363780,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7284732797476105,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7040210179967197,[6, 2, 7, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨12730670510793998,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t18742 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c18744 : Cut := ⟨18744,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f18744 : AnnotatedLeaf := [⟨⟨16811631668602558,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9171673955724294,[2, 1, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨19018674925363780,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7284732797476105,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7040210179967197,[6, 2, 7, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨12730670510793998,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t18744 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c18851 : Cut := ⟨18851,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(2719696793371278,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f18851 : AnnotatedLeaf := [⟨⟨11655208685992509,[0, 9, 2, 7, 1, 3, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13841508218754874,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨3104198060712700,[0, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8037842165102757,[0, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17958651151854541,[0, 6, 2, 1, 3, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17460185755510552,[0, 6, 2, 7, 1, 3, 5]⟩,(.rotate 6 .terminal)⟩]
def t18851 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) .done .done))
def c19305 : Cut := ⟨19305,[(0,2358079250676146),(314803579965265592,315687859684269147),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(10828081685712504,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f19305 : AnnotatedLeaf := [⟨⟨1422202390851246,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20177595584962255,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2613452698821154,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20035062277248314,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16554059564928570,[4, 12, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11255221521116395,[5, 12, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t19305 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done .done) .done)
def cuts : List Cut := [c18451,c18471,c18477,c18653,c18742,c18744,c18851,c19305]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18451,t18451,c18451.box),(f18471,t18471,c18471.box),(f18477,t18477,c18477.box),(f18653,t18653,c18653.box),(f18742,t18742,c18742.box),(f18744,t18744,c18744.box),(f18851,t18851,c18851.box),(f19305,t19305,c19305.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18451 : FifthStrict.CornerKernel.rawCheck f18451 t18451 c18451.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18451 : StrictCut c18451 := physical c18451 f18451 t18451 check18451
theorem check18471 : FifthStrict.CornerKernel.rawCheck f18471 t18471 c18471.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18471 : StrictCut c18471 := physical c18471 f18471 t18471 check18471
theorem check18477 : FifthStrict.CornerKernel.rawCheck f18477 t18477 c18477.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18477 : StrictCut c18477 := physical c18477 f18477 t18477 check18477
theorem check18653 : FifthStrict.CornerKernel.rawCheck f18653 t18653 c18653.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18653 : StrictCut c18653 := physical c18653 f18653 t18653 check18653
theorem check18742 : FifthStrict.CornerKernel.rawCheck f18742 t18742 c18742.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18742 : StrictCut c18742 := physical c18742 f18742 t18742 check18742
theorem check18744 : FifthStrict.CornerKernel.rawCheck f18744 t18744 c18744.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18744 : StrictCut c18744 := physical c18744 f18744 t18744 check18744
theorem check18851 : FifthStrict.CornerKernel.rawCheck f18851 t18851 c18851.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18851 : StrictCut c18851 := physical c18851 f18851 t18851 check18851
theorem check19305 : FifthStrict.CornerKernel.rawCheck f19305 t19305 c19305.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19305 : StrictCut c19305 := physical c19305 f19305 t19305 check19305
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18451
  · exact area18471
  · exact area18477
  · exact area18653
  · exact area18742
  · exact area18744
  · exact area18851
  · exact area19305
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0418
