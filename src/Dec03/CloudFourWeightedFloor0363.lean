import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0363
def c31833 : Cut := ⟨31833,[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,14148475504056880),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31833 : AnnotatedLeaf := [⟨⟨12718291160253470,[0, 6, 2, 1, 11, 3, 5]⟩,(.rotate 2 .terminal)⟩,⟨⟨24293725460347342,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩,⟨⟨35045577417327122,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t31833 : CornerProof.Search := .done
def c31834 : Cut := ⟨31834,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-2039772595028460,0),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f31834 : AnnotatedLeaf := [⟨⟨54655292706766501,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12043292164549631,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨5359009166611802,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t31834 : CornerProof.Search := .done
def c31845 : Cut := ⟨31845,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f31845 : AnnotatedLeaf := [⟨⟨7490867092049277,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16850269022583289,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨47716457923295368,[0, 9, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t31845 : CornerProof.Search := .done
def c31859 : Cut := ⟨31859,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(1359848396685639,2719696793371278),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f31859 : AnnotatedLeaf := [⟨⟨12494606373961233,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨1415264397466898,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨58147723266499804,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t31859 : CornerProof.Search := .done
def c31868 : Cut := ⟨31868,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,10611356628042660),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-629094501292487)]⟩
def f31868 : AnnotatedLeaf := [⟨⟨15402089781621686,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨17781581342112579,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨38873922914193669,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t31868 : CornerProof.Search := .done
def c31883 : Cut := ⟨31883,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(5305678314021330,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f31883 : AnnotatedLeaf := [⟨⟨15402089781621686,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨17781581342112579,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38873922914193669,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t31883 : CornerProof.Search := .done
def c31886 : Cut := ⟨31886,[(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2690900777353873)]⟩
def f31886 : AnnotatedLeaf := [⟨⟨37675128935577854,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨16400900716455390,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17981564385894691,[6, 2, 7, 10, 1, 11, 3, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t31886 : CornerProof.Search := .done
def c31898 : Cut := ⟨31898,[(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f31898 : AnnotatedLeaf := [⟨⟨15402089781621686,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨17781581342112579,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38873922914193669,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t31898 : CornerProof.Search := .done
def c31923 : Cut := ⟨31923,[(68384298269608258,69563337894946331),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f31923 : AnnotatedLeaf := [⟨⟨5579635246793309,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21468398359011955,[6, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨45009560432122671,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩]
def t31923 : CornerProof.Search := .done
def c31929 : Cut := ⟨31929,[(68973818082277294,69563337894946331),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(1359848396685639,1699810495857048),(-8072702332061615,-7534522176590841),(-2889677842956984,-2719696793371279),(-9418152720738551,-9149062643003164),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f31929 : AnnotatedLeaf := [⟨⟨6010833798238981,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨43437347244966573,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22609412994722380,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t31929 : CornerProof.Search := .done
def c31947 : Cut := ⟨31947,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8610882487532389,-8072702332061615),(-1359848396685640,-679924198342820),(-10763603109415486,-9687242798473938),(0,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f31947 : AnnotatedLeaf := [⟨⟨16008470159408439,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22813687410735839,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨33235436467783656,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t31947 : CornerProof.Search := .done
def c31958 : Cut := ⟨31958,[(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,12379916066049770),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f31958 : AnnotatedLeaf := [⟨⟨38642596530985226,[0, 9, 6, 2, 1, 11, 3, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23102800348299328,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10312197158643381,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t31958 : CornerProof.Search := .done
def c31965 : Cut := ⟨31965,[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f31965 : AnnotatedLeaf := [⟨⟨23779587969645669,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨26630877926516080,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨21647128141766186,[0, 9, 2, 7, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩]
def t31965 : CornerProof.Search := .done
def c31966 : Cut := ⟨31966,[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f31966 : AnnotatedLeaf := [⟨⟨18904187946458875,[0, 9, 2, 7, 3, 1, 8, 4, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2706097868051658,[0, 2, 10, 11, 5]⟩,.terminal⟩,⟨⟨50447308223417401,[0, 6, 2, 7, 10, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t31966 : CornerProof.Search := .done
def c31974 : Cut := ⟨31974,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(4079545190056917,6799241983428195),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f31974 : AnnotatedLeaf := [⟨⟨16515306558509408,[0, 2, 7, 10, 11, 1, 5]⟩,.terminal⟩,⟨⟨40628008138481133,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14914279340937394,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t31974 : CornerProof.Search := .done
def c31981 : Cut := ⟨31981,[(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]⟩
def f31981 : AnnotatedLeaf := [⟨⟨20621757318197107,[0, 9, 2, 7, 10, 11, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨190263033215829,[0, 9, 6, 2, 7, 10, 11, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨51245573686514999,[0, 6, 2, 7, 10, 11, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31981 : CornerProof.Search := .done
def c31986 : Cut := ⟨31986,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,10878787173485113),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]⟩
def f31986 : AnnotatedLeaf := [⟨⟨22464503083441880,[0, 9, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨24423828616916959,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25169262337569096,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t31986 : CornerProof.Search := .done
def c31988 : Cut := ⟨31988,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f31988 : AnnotatedLeaf := [⟨⟨24109972254482350,[0, 9, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8008487702731556,[0, 9, 2, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨39939134080714028,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31988 : CornerProof.Search := .done
def cuts : List Cut := [c31833,c31834,c31845,c31859,c31868,c31883,c31886,c31898,c31923,c31929,c31947,c31958,c31965,c31966,c31974,c31981,c31986,c31988]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31833,t31833,c31833.box),(f31834,t31834,c31834.box),(f31845,t31845,c31845.box),(f31859,t31859,c31859.box),(f31868,t31868,c31868.box),(f31883,t31883,c31883.box),(f31886,t31886,c31886.box),(f31898,t31898,c31898.box),(f31923,t31923,c31923.box),(f31929,t31929,c31929.box),(f31947,t31947,c31947.box),(f31958,t31958,c31958.box),(f31965,t31965,c31965.box),(f31966,t31966,c31966.box),(f31974,t31974,c31974.box),(f31981,t31981,c31981.box),(f31986,t31986,c31986.box),(f31988,t31988,c31988.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31833 : FifthStrict.CornerKernel.rawCheck f31833 t31833 c31833.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31833 : StrictCut c31833 := physical c31833 f31833 t31833 check31833
theorem check31834 : FifthStrict.CornerKernel.rawCheck f31834 t31834 c31834.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31834 : StrictCut c31834 := physical c31834 f31834 t31834 check31834
theorem check31845 : FifthStrict.CornerKernel.rawCheck f31845 t31845 c31845.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31845 : StrictCut c31845 := physical c31845 f31845 t31845 check31845
theorem check31859 : FifthStrict.CornerKernel.rawCheck f31859 t31859 c31859.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31859 : StrictCut c31859 := physical c31859 f31859 t31859 check31859
theorem check31868 : FifthStrict.CornerKernel.rawCheck f31868 t31868 c31868.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31868 : StrictCut c31868 := physical c31868 f31868 t31868 check31868
theorem check31883 : FifthStrict.CornerKernel.rawCheck f31883 t31883 c31883.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31883 : StrictCut c31883 := physical c31883 f31883 t31883 check31883
theorem check31886 : FifthStrict.CornerKernel.rawCheck f31886 t31886 c31886.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31886 : StrictCut c31886 := physical c31886 f31886 t31886 check31886
theorem check31898 : FifthStrict.CornerKernel.rawCheck f31898 t31898 c31898.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31898 : StrictCut c31898 := physical c31898 f31898 t31898 check31898
theorem check31923 : FifthStrict.CornerKernel.rawCheck f31923 t31923 c31923.box = true := check_of_batch batchCheckOK 8 rfl
theorem area31923 : StrictCut c31923 := physical c31923 f31923 t31923 check31923
theorem check31929 : FifthStrict.CornerKernel.rawCheck f31929 t31929 c31929.box = true := check_of_batch batchCheckOK 9 rfl
theorem area31929 : StrictCut c31929 := physical c31929 f31929 t31929 check31929
theorem check31947 : FifthStrict.CornerKernel.rawCheck f31947 t31947 c31947.box = true := check_of_batch batchCheckOK 10 rfl
theorem area31947 : StrictCut c31947 := physical c31947 f31947 t31947 check31947
theorem check31958 : FifthStrict.CornerKernel.rawCheck f31958 t31958 c31958.box = true := check_of_batch batchCheckOK 11 rfl
theorem area31958 : StrictCut c31958 := physical c31958 f31958 t31958 check31958
theorem check31965 : FifthStrict.CornerKernel.rawCheck f31965 t31965 c31965.box = true := check_of_batch batchCheckOK 12 rfl
theorem area31965 : StrictCut c31965 := physical c31965 f31965 t31965 check31965
theorem check31966 : FifthStrict.CornerKernel.rawCheck f31966 t31966 c31966.box = true := check_of_batch batchCheckOK 13 rfl
theorem area31966 : StrictCut c31966 := physical c31966 f31966 t31966 check31966
theorem check31974 : FifthStrict.CornerKernel.rawCheck f31974 t31974 c31974.box = true := check_of_batch batchCheckOK 14 rfl
theorem area31974 : StrictCut c31974 := physical c31974 f31974 t31974 check31974
theorem check31981 : FifthStrict.CornerKernel.rawCheck f31981 t31981 c31981.box = true := check_of_batch batchCheckOK 15 rfl
theorem area31981 : StrictCut c31981 := physical c31981 f31981 t31981 check31981
theorem check31986 : FifthStrict.CornerKernel.rawCheck f31986 t31986 c31986.box = true := check_of_batch batchCheckOK 16 rfl
theorem area31986 : StrictCut c31986 := physical c31986 f31986 t31986 check31986
theorem check31988 : FifthStrict.CornerKernel.rawCheck f31988 t31988 c31988.box = true := check_of_batch batchCheckOK 17 rfl
theorem area31988 : StrictCut c31988 := physical c31988 f31988 t31988 check31988
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31833
  · exact area31834
  · exact area31845
  · exact area31859
  · exact area31868
  · exact area31883
  · exact area31886
  · exact area31898
  · exact area31923
  · exact area31929
  · exact area31947
  · exact area31958
  · exact area31965
  · exact area31966
  · exact area31974
  · exact area31981
  · exact area31986
  · exact area31988
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0363
