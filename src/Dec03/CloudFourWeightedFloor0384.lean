import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0384
def c33813 : Cut := ⟨33813,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f33813 : AnnotatedLeaf := [⟨⟨21253789226688794,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21387435815445225,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29416368995793915,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t33813 : CornerProof.Search := .done
def c33818 : Cut := ⟨33818,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(9518938776799473,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,8159090380113834),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]⟩
def f33818 : AnnotatedLeaf := [⟨⟨45220268798650182,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26083729771121721,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨753595468156031,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t33818 : CornerProof.Search := .done
def c33822 : Cut := ⟨33822,[(67205258644270184,68384298269608258),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8515610818999202,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f33822 : AnnotatedLeaf := [⟨⟨26955019069347721,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17631319442874088,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27471255525706125,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t33822 : CornerProof.Search := .done
def c33823 : Cut := ⟨33823,[(67205258644270184,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-7265432098855454),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33823 : AnnotatedLeaf := [⟨⟨34072782099589368,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨11096579017679335,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26888232920659232,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t33823 : CornerProof.Search := .done
def c33826 : Cut := ⟨33826,[(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f33826 : AnnotatedLeaf := [⟨⟨18028368099065334,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨32663005824657180,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨21366220114205420,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩]
def t33826 : CornerProof.Search := .done
def c33827 : Cut := ⟨33827,[(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f33827 : AnnotatedLeaf := [⟨⟨7651273485679519,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21512513005375778,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨42893807546872638,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t33827 : CornerProof.Search := .done
def c33828 : Cut := ⟨33828,[(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f33828 : AnnotatedLeaf := [⟨⟨12948453793082984,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨43812750276067141,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15296389968777810,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t33828 : CornerProof.Search := .done
def c33838 : Cut := ⟨33838,[(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,10611356628042660),(679924198342819,1359848396685639),(-8552120960746339,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f33838 : AnnotatedLeaf := [⟨⟨12477336703163469,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22359367040874644,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37220890293889821,[0, 9, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t33838 : CornerProof.Search := .done
def c33842 : Cut := ⟨33842,[(70742377520284405,71921417145622478),(342658391113877575,343100530973379353),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-8072702332061615,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f33842 : AnnotatedLeaf := [⟨⟨22389555669263099,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨267554097793320,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨49400484270871515,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33842 : CornerProof.Search := .done
def c33845 : Cut := ⟨33845,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33845 : AnnotatedLeaf := [⟨⟨29819703337790388,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38803820968878081,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨3434069731259466,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩]
def t33845 : CornerProof.Search := .done
def c33849 : Cut := ⟨33849,[(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33849 : AnnotatedLeaf := [⟨⟨9464151487990346,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24197510005644956,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨38395932544292632,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t33849 : CornerProof.Search := .done
def c33850 : Cut := ⟨33850,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(8159090380113834,9518938776799473),(-10709227728378525,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292)]⟩
def f33850 : AnnotatedLeaf := [⟨⟨40841569769559765,[9, 6, 2, 7, 10, 1, 5, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13578222308161648,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17637801960206522,[9, 2, 7, 1, 3, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t33850 : CornerProof.Search := .done
def c33855 : Cut := ⟨33855,[(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f33855 : AnnotatedLeaf := [⟨⟨20739077653135420,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15505437752754327,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨35813078632038187,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t33855 : CornerProof.Search := .done
def c33861 : Cut := ⟨33861,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(0,679924198342819),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f33861 : AnnotatedLeaf := [⟨⟨22727673580497131,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨31484076171772735,[0, 9, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17845844285658068,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t33861 : CornerProof.Search := .done
def c33863 : Cut := ⟨33863,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-10225422953944712,-9687242798473938),(-2039772595028460,-1359848396685640),(-11839963420357035,-11301783264886261),(679924198342819,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f33863 : AnnotatedLeaf := [⟨⟨19454453529544097,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26227446336587359,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26375694171796478,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t33863 : CornerProof.Search := .done
def c33881 : Cut := ⟨33881,[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(1359848396685639,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f33881 : AnnotatedLeaf := [⟨⟨28226006725612931,[0, 9, 2, 7, 1, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨10486167897599377,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33345419414715626,[0, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t33881 : CornerProof.Search := .done
def c33887 : Cut := ⟨33887,[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(0,1768559438007110),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f33887 : AnnotatedLeaf := [⟨⟨25860229452270220,[0, 6, 2, 7, 10, 11, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨11360287041658435,[0, 2, 7, 10, 11, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨34837077543999279,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t33887 : CornerProof.Search := .done
def c33894 : Cut := ⟨33894,[(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f33894 : AnnotatedLeaf := [⟨⟨256298485699368,[0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨41485778927662460,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30315516624566107,[0, 9, 6, 2, 7, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33894 : CornerProof.Search := .done
def cuts : List Cut := [c33813,c33818,c33822,c33823,c33826,c33827,c33828,c33838,c33842,c33845,c33849,c33850,c33855,c33861,c33863,c33881,c33887,c33894]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33813,t33813,c33813.box),(f33818,t33818,c33818.box),(f33822,t33822,c33822.box),(f33823,t33823,c33823.box),(f33826,t33826,c33826.box),(f33827,t33827,c33827.box),(f33828,t33828,c33828.box),(f33838,t33838,c33838.box),(f33842,t33842,c33842.box),(f33845,t33845,c33845.box),(f33849,t33849,c33849.box),(f33850,t33850,c33850.box),(f33855,t33855,c33855.box),(f33861,t33861,c33861.box),(f33863,t33863,c33863.box),(f33881,t33881,c33881.box),(f33887,t33887,c33887.box),(f33894,t33894,c33894.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33813 : FifthStrict.CornerKernel.rawCheck f33813 t33813 c33813.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33813 : StrictCut c33813 := physical c33813 f33813 t33813 check33813
theorem check33818 : FifthStrict.CornerKernel.rawCheck f33818 t33818 c33818.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33818 : StrictCut c33818 := physical c33818 f33818 t33818 check33818
theorem check33822 : FifthStrict.CornerKernel.rawCheck f33822 t33822 c33822.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33822 : StrictCut c33822 := physical c33822 f33822 t33822 check33822
theorem check33823 : FifthStrict.CornerKernel.rawCheck f33823 t33823 c33823.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33823 : StrictCut c33823 := physical c33823 f33823 t33823 check33823
theorem check33826 : FifthStrict.CornerKernel.rawCheck f33826 t33826 c33826.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33826 : StrictCut c33826 := physical c33826 f33826 t33826 check33826
theorem check33827 : FifthStrict.CornerKernel.rawCheck f33827 t33827 c33827.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33827 : StrictCut c33827 := physical c33827 f33827 t33827 check33827
theorem check33828 : FifthStrict.CornerKernel.rawCheck f33828 t33828 c33828.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33828 : StrictCut c33828 := physical c33828 f33828 t33828 check33828
theorem check33838 : FifthStrict.CornerKernel.rawCheck f33838 t33838 c33838.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33838 : StrictCut c33838 := physical c33838 f33838 t33838 check33838
theorem check33842 : FifthStrict.CornerKernel.rawCheck f33842 t33842 c33842.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33842 : StrictCut c33842 := physical c33842 f33842 t33842 check33842
theorem check33845 : FifthStrict.CornerKernel.rawCheck f33845 t33845 c33845.box = true := check_of_batch batchCheckOK 9 rfl
theorem area33845 : StrictCut c33845 := physical c33845 f33845 t33845 check33845
theorem check33849 : FifthStrict.CornerKernel.rawCheck f33849 t33849 c33849.box = true := check_of_batch batchCheckOK 10 rfl
theorem area33849 : StrictCut c33849 := physical c33849 f33849 t33849 check33849
theorem check33850 : FifthStrict.CornerKernel.rawCheck f33850 t33850 c33850.box = true := check_of_batch batchCheckOK 11 rfl
theorem area33850 : StrictCut c33850 := physical c33850 f33850 t33850 check33850
theorem check33855 : FifthStrict.CornerKernel.rawCheck f33855 t33855 c33855.box = true := check_of_batch batchCheckOK 12 rfl
theorem area33855 : StrictCut c33855 := physical c33855 f33855 t33855 check33855
theorem check33861 : FifthStrict.CornerKernel.rawCheck f33861 t33861 c33861.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33861 : StrictCut c33861 := physical c33861 f33861 t33861 check33861
theorem check33863 : FifthStrict.CornerKernel.rawCheck f33863 t33863 c33863.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33863 : StrictCut c33863 := physical c33863 f33863 t33863 check33863
theorem check33881 : FifthStrict.CornerKernel.rawCheck f33881 t33881 c33881.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33881 : StrictCut c33881 := physical c33881 f33881 t33881 check33881
theorem check33887 : FifthStrict.CornerKernel.rawCheck f33887 t33887 c33887.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33887 : StrictCut c33887 := physical c33887 f33887 t33887 check33887
theorem check33894 : FifthStrict.CornerKernel.rawCheck f33894 t33894 c33894.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33894 : StrictCut c33894 := physical c33894 f33894 t33894 check33894
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33813
  · exact area33818
  · exact area33822
  · exact area33823
  · exact area33826
  · exact area33827
  · exact area33828
  · exact area33838
  · exact area33842
  · exact area33845
  · exact area33849
  · exact area33850
  · exact area33855
  · exact area33861
  · exact area33863
  · exact area33881
  · exact area33887
  · exact area33894
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0384
