import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0775
def c21700 : Cut := ⟨21700,[(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]⟩
def f21700 : AnnotatedLeaf := [⟨⟨980429315422914,[0, 9, 2, 8, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19871299000890948,[0, 9, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6597679346879963,[2, 7, 3, 5, 0, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11485675758080526,[0, 6, 2, 8, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9390810682853640,[2, 7, 8, 11, 5, 0, 6]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨23731699933799943,[2, 7, 10, 1, 5, 0, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t21700 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) (.branch (0,3) .done .done) .done)) .done)
def c21751 : Cut := ⟨21751,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21751 : AnnotatedLeaf := [⟨⟨18727311647865799,[0, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11340851750792971,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22209286780899060,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7555622737350994,[0, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1330117831032475,[0, 9, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10894403289986634,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t21751 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) (.branch (2,3) .done .done) .done)) .done)
def c25506 : Cut := ⟨25506,[(71190887830720333,71232063598742005),(344769256677002903,344869090411386463),(3597886077638097,3886116453789807),(-13935491528299065,-13647261152147355),(-7534522176590841,-7334798065236749),(-14073110761309414,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f25506 : AnnotatedLeaf := [⟨⟨4328241275326111,[6, 2, 7, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11760494702772305,[6, 2, 7, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨21129062071037565,[6, 2, 7, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8978335216354813,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨16816485396079359,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9044975376357781,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t25506 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done (.branch (1,3) .done .done))) .done)
def c25862 : Cut := ⟨25862,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8242485876285661,-6458161865649292),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f25862 : AnnotatedLeaf := [⟨⟨13900876398425129,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3330849530209074,[2, 7, 1, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11036361855436125,[2, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15749020451006605,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13820554663042179,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14219931139808821,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t25862 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (1,3) .done (.branch (0,0) .done .done))) .done)
def c26001 : Cut := ⟨26001,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,1359848396685639),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f26001 : AnnotatedLeaf := [⟨⟨3557949702343521,[0, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16357418642197112,[0, 6, 2, 7, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨11176702882909056,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23557200868564460,[0, 6, 2, 7, 1, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨17132704599080065,[0, 6, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨275617342833718,[0, 6, 2, 7, 1, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t26001 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done .done) .done)) .done)
def c26118 : Cut := ⟨26118,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f26118 : AnnotatedLeaf := [⟨⟨17995455072412571,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9939254938191958,[0, 2, 7, 11, 3, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨7124776900272515,[0, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13060077334367556,[0, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13135552908321079,[0, 9, 2, 7, 10, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10802476884362254,[0, 2, 7, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t26118 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done (.branch (1,1) .done .done))) .done)
def c26614 : Cut := ⟨26614,[(58951981266903670,60131020892241743),(328952055469322472,339563412097365133),(3537118876014220,5305678314021330),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f26614 : AnnotatedLeaf := [⟨⟨18339996945095448,[2, 7, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16498937523102188,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21211513108324335,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2417981270840932,[2, 10, 1, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10036304411685249,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3552860778879781,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t26614 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) .done (.branch (0,3) .done (.branch (1,0) .done .done))))
def c26620 : Cut := ⟨26620,[(58951981266903670,60131020892241743),(328952055469322472,336026293221350912),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f26620 : AnnotatedLeaf := [⟨⟨1548724789400336,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19232966716042798,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5616778702734446,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16214739994315997,[0, 9, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11881842861666313,[2, 7, 10, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17562540973768044,[2, 10, 1, 11, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t26620 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (2,1) (.branch (1,3) .done .done) .done)) .done)
def cuts : List Cut := [c21700,c21751,c25506,c25862,c26001,c26118,c26614,c26620]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21700,t21700,c21700.box),(f21751,t21751,c21751.box),(f25506,t25506,c25506.box),(f25862,t25862,c25862.box),(f26001,t26001,c26001.box),(f26118,t26118,c26118.box),(f26614,t26614,c26614.box),(f26620,t26620,c26620.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21700 : FifthStrict.CornerKernel.rawCheck f21700 t21700 c21700.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21700 : StrictCut c21700 := physical c21700 f21700 t21700 check21700
theorem check21751 : FifthStrict.CornerKernel.rawCheck f21751 t21751 c21751.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21751 : StrictCut c21751 := physical c21751 f21751 t21751 check21751
theorem check25506 : FifthStrict.CornerKernel.rawCheck f25506 t25506 c25506.box = true := check_of_batch batchCheckOK 2 rfl
theorem area25506 : StrictCut c25506 := physical c25506 f25506 t25506 check25506
theorem check25862 : FifthStrict.CornerKernel.rawCheck f25862 t25862 c25862.box = true := check_of_batch batchCheckOK 3 rfl
theorem area25862 : StrictCut c25862 := physical c25862 f25862 t25862 check25862
theorem check26001 : FifthStrict.CornerKernel.rawCheck f26001 t26001 c26001.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26001 : StrictCut c26001 := physical c26001 f26001 t26001 check26001
theorem check26118 : FifthStrict.CornerKernel.rawCheck f26118 t26118 c26118.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26118 : StrictCut c26118 := physical c26118 f26118 t26118 check26118
theorem check26614 : FifthStrict.CornerKernel.rawCheck f26614 t26614 c26614.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26614 : StrictCut c26614 := physical c26614 f26614 t26614 check26614
theorem check26620 : FifthStrict.CornerKernel.rawCheck f26620 t26620 c26620.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26620 : StrictCut c26620 := physical c26620 f26620 t26620 check26620
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21700
  · exact area21751
  · exact area25506
  · exact area25862
  · exact area26001
  · exact area26118
  · exact area26614
  · exact area26620
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0775
