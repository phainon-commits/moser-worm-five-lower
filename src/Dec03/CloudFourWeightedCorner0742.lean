import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0742
def c18087 : Cut := ⟨18087,[(62489100142917890,63668139768255964),(86659412462348393,88427971900355503),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f18087 : AnnotatedLeaf := [⟨⟨7682515072032252,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28204931824911876,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3199764877151066,[0, 9, 8, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19454881983998246,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13515500279834492,[0, 9, 8, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18087 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done)))
def c18249 : Cut := ⟨18249,[(11790396253380733,14148475504056880),(141484755040568805,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,14069098238413593),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f18249 : AnnotatedLeaf := [⟨⟨1739414041355222,[0, 2, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5383296816458326,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9587080427331127,[4, 0, 9, 8, 1, 11]⟩,.terminal⟩,⟨⟨6617380246760522,[0, 9, 2, 1, 11, 6, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨48730422506022736,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t18249 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (2,0) (.branch (2,1) .done .done) .done)) .done)
def c18602 : Cut := ⟨18602,[(66026219018932111,75458536021636699),(325414936593308252,328952055469322472),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]⟩
def f18602 : AnnotatedLeaf := [⟨⟨15056670839306268,[7, 9, 1, 0, 11, 6]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2241596458369477,[0, 6, 2, 9, 8, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18573153197720813,[0, 6, 2, 9, 3, 5, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8882732731407398,[0, 11, 2, 8, 1, 5]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨27303440811123977,[0, 11, 6, 7, 8, 1, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t18602 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) .done (.branch (0,0) (.branch (2,3) .done .done) .done)))
def c18647 : Cut := ⟨18647,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(3537118876014220,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-1076360310941549)]⟩
def f18647 : AnnotatedLeaf := [⟨⟨6555853660535835,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6318117427233420,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18235645010907166,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29419430362676617,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11528547576574896,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t18647 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) (.branch (1,3) .done (.branch (1,0) .done .done)))
def c18648 : Cut := ⟨18648,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f18648 : AnnotatedLeaf := [⟨⟨11638003073556512,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7232201737790747,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26059413817957848,[4, 0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20733352698022460,[6, 2, 7, 10, 1, 8, 5, 4, 0]⟩,(.rotate 8 .terminal)⟩,⟨⟨6394622710600367,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t18648 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done (.branch (1,1) .done (.branch (2,3) .done .done))) .done)
def c18809 : Cut := ⟨18809,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f18809 : AnnotatedLeaf := [⟨⟨8379935224129914,[0, 6, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16713989288511534,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨10805688120234867,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨26183439368630671,[0, 9, 6, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9974542036420948,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t18809 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (1,3) (.branch (1,1) .done .done) .done) .done))
def c19190 : Cut := ⟨19190,[(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f19190 : AnnotatedLeaf := [⟨⟨949554582882256,[0, 9, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14329928224359151,[0, 9, 2, 10, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨23078605953315789,[0, 9, 7, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23337186070931354,[0, 9, 7, 8, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10362319206439384,[0, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t19190 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (0,0) .done (.branch (1,0) .done .done))))
def c19326 : Cut := ⟨19326,[(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f19326 : AnnotatedLeaf := [⟨⟨9209700693653147,[4, 12, 9, 7, 1, 11]⟩,(.rotate 3 .terminal)⟩,⟨⟨30366042400699185,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9874089941254134,[4, 12, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13623216799261187,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8984544203060279,[5, 12, 9, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t19326 : CornerProof.Search := (.branch (0,3) (.branch (1,0) (.branch (2,1) .done (.branch (0,0) .done .done)) .done) .done)
def cuts : List Cut := [c18087,c18249,c18602,c18647,c18648,c18809,c19190,c19326]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18087,t18087,c18087.box),(f18249,t18249,c18249.box),(f18602,t18602,c18602.box),(f18647,t18647,c18647.box),(f18648,t18648,c18648.box),(f18809,t18809,c18809.box),(f19190,t19190,c19190.box),(f19326,t19326,c19326.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18087 : FifthStrict.CornerKernel.rawCheck f18087 t18087 c18087.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18087 : StrictCut c18087 := physical c18087 f18087 t18087 check18087
theorem check18249 : FifthStrict.CornerKernel.rawCheck f18249 t18249 c18249.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18249 : StrictCut c18249 := physical c18249 f18249 t18249 check18249
theorem check18602 : FifthStrict.CornerKernel.rawCheck f18602 t18602 c18602.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18602 : StrictCut c18602 := physical c18602 f18602 t18602 check18602
theorem check18647 : FifthStrict.CornerKernel.rawCheck f18647 t18647 c18647.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18647 : StrictCut c18647 := physical c18647 f18647 t18647 check18647
theorem check18648 : FifthStrict.CornerKernel.rawCheck f18648 t18648 c18648.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18648 : StrictCut c18648 := physical c18648 f18648 t18648 check18648
theorem check18809 : FifthStrict.CornerKernel.rawCheck f18809 t18809 c18809.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18809 : StrictCut c18809 := physical c18809 f18809 t18809 check18809
theorem check19190 : FifthStrict.CornerKernel.rawCheck f19190 t19190 c19190.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19190 : StrictCut c19190 := physical c19190 f19190 t19190 check19190
theorem check19326 : FifthStrict.CornerKernel.rawCheck f19326 t19326 c19326.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19326 : StrictCut c19326 := physical c19326 f19326 t19326 check19326
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18087
  · exact area18249
  · exact area18602
  · exact area18647
  · exact area18648
  · exact area18809
  · exact area19190
  · exact area19326
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0742
