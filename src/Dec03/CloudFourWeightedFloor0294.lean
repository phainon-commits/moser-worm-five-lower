import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0294
def c17669 : Cut := ⟨17669,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f17669 : AnnotatedLeaf := [⟨⟨12363581901357829,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨11917756954913326,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨47776255181656780,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t17669 : CornerProof.Search := .done
def c17675 : Cut := ⟨17675,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f17675 : AnnotatedLeaf := [⟨⟨2710967087911177,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨6138915955468616,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨63207710994548142,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t17675 : CornerProof.Search := .done
def c17679 : Cut := ⟨17679,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f17679 : AnnotatedLeaf := [⟨⟨2056351804423088,[6, 2, 7, 10, 1, 4, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨6496077346652950,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨63505164886851896,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t17679 : CornerProof.Search := .done
def c17693 : Cut := ⟨17693,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f17693 : AnnotatedLeaf := [⟨⟨33839152466789615,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨114480493606960,[2, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨38103961077531359,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,.terminal⟩]
def t17693 : CornerProof.Search := .done
def c17694 : Cut := ⟨17694,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]⟩
def f17694 : AnnotatedLeaf := [⟨⟨33839152466789615,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨114480493606960,[2, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨38103961077531359,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t17694 : CornerProof.Search := .done
def c17695 : Cut := ⟨17695,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f17695 : AnnotatedLeaf := [⟨⟨33839152466789615,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨114480493606960,[2, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨38103961077531359,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t17695 : CornerProof.Search := .done
def c17701 : Cut := ⟨17701,[(71331897332953441,71921417145622478),(345311230270888240,345753370130390018),(5305678314021330,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-9956332876209325,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f17701 : AnnotatedLeaf := [⟨⟨12363581901357829,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨11917756954913326,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨47776255181656780,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t17701 : CornerProof.Search := .done
def c17718 : Cut := ⟨17718,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-287631577545256)]⟩
def f17718 : AnnotatedLeaf := [⟨⟨27963490822469594,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨22073864526701059,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22020238688757281,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17718 : CornerProof.Search := .done
def c17724 : Cut := ⟨17724,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-6458161865649292,-5381801554707744),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f17724 : AnnotatedLeaf := [⟨⟨41699492023803759,[6, 2, 10, 1, 11, 3, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4160829506809822,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨26197272507314353,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t17724 : CornerProof.Search := .done
def c17763 : Cut := ⟨17763,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f17763 : AnnotatedLeaf := [⟨⟨17168188424515320,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨6866488255883414,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨48022917357529201,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17763 : CornerProof.Search := .done
def c17782 : Cut := ⟨17782,[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-10878787173485114,-10198862975142295),(-7974028103937957,-6458161865649292),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-4079545190056918,0),(-4228106151540929,0)]⟩
def f17782 : AnnotatedLeaf := [⟨⟨16900568105525524,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨17648537749084639,[0, 6, 2, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨37508488183317772,[0, 6, 2, 7, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t17782 : CornerProof.Search := .done
def c17783 : Cut := ⟨17783,[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-10878787173485114,-10198862975142295),(-7804281309086870,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-5439393586742557,0),(-4065384972108540,0)]⟩
def f17783 : AnnotatedLeaf := [⟨⟨16900568105525524,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨17648537749084639,[0, 6, 2, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨37508488183317772,[0, 6, 2, 7, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t17783 : CornerProof.Search := .done
def c17784 : Cut := ⟨17784,[(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-8159090380113836,-6799241983428197),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,-70382254976546)]⟩
def f17784 : AnnotatedLeaf := [⟨⟨2510961363768525,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨52558368026731530,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨16988264647427880,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩]
def t17784 : CornerProof.Search := .done
def c17785 : Cut := ⟨17785,[(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,-69943424228855)]⟩
def f17785 : AnnotatedLeaf := [⟨⟨2510961363768525,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨52558368026731530,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨16988264647427880,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩]
def t17785 : CornerProof.Search := .done
def c17791 : Cut := ⟨17791,[(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f17791 : AnnotatedLeaf := [⟨⟨2822878656347572,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19872337783166599,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨49362377598413764,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17791 : CornerProof.Search := .done
def c17793 : Cut := ⟨17793,[(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f17793 : AnnotatedLeaf := [⟨⟨42017202170482704,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨761990754322202,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨29278401113123029,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17793 : CornerProof.Search := .done
def c17810 : Cut := ⟨17810,[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-1076360310941549)]⟩
def f17810 : AnnotatedLeaf := [⟨⟨16261041970459354,[0, 9, 6, 2, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5102106328512229,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨50694445738956351,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t17810 : CornerProof.Search := .done
def c17817 : Cut := ⟨17817,[(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f17817 : AnnotatedLeaf := [⟨⟨19449471755722691,[9, 6, 1, 11, 8, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨16507902568664417,[8, 0, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36100219713540827,[9, 6, 10, 1, 11, 7, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t17817 : CornerProof.Search := .done
def cuts : List Cut := [c17669,c17675,c17679,c17693,c17694,c17695,c17701,c17718,c17724,c17763,c17782,c17783,c17784,c17785,c17791,c17793,c17810,c17817]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17669,t17669,c17669.box),(f17675,t17675,c17675.box),(f17679,t17679,c17679.box),(f17693,t17693,c17693.box),(f17694,t17694,c17694.box),(f17695,t17695,c17695.box),(f17701,t17701,c17701.box),(f17718,t17718,c17718.box),(f17724,t17724,c17724.box),(f17763,t17763,c17763.box),(f17782,t17782,c17782.box),(f17783,t17783,c17783.box),(f17784,t17784,c17784.box),(f17785,t17785,c17785.box),(f17791,t17791,c17791.box),(f17793,t17793,c17793.box),(f17810,t17810,c17810.box),(f17817,t17817,c17817.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17669 : FifthStrict.CornerKernel.rawCheck f17669 t17669 c17669.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17669 : StrictCut c17669 := physical c17669 f17669 t17669 check17669
theorem check17675 : FifthStrict.CornerKernel.rawCheck f17675 t17675 c17675.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17675 : StrictCut c17675 := physical c17675 f17675 t17675 check17675
theorem check17679 : FifthStrict.CornerKernel.rawCheck f17679 t17679 c17679.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17679 : StrictCut c17679 := physical c17679 f17679 t17679 check17679
theorem check17693 : FifthStrict.CornerKernel.rawCheck f17693 t17693 c17693.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17693 : StrictCut c17693 := physical c17693 f17693 t17693 check17693
theorem check17694 : FifthStrict.CornerKernel.rawCheck f17694 t17694 c17694.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17694 : StrictCut c17694 := physical c17694 f17694 t17694 check17694
theorem check17695 : FifthStrict.CornerKernel.rawCheck f17695 t17695 c17695.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17695 : StrictCut c17695 := physical c17695 f17695 t17695 check17695
theorem check17701 : FifthStrict.CornerKernel.rawCheck f17701 t17701 c17701.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17701 : StrictCut c17701 := physical c17701 f17701 t17701 check17701
theorem check17718 : FifthStrict.CornerKernel.rawCheck f17718 t17718 c17718.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17718 : StrictCut c17718 := physical c17718 f17718 t17718 check17718
theorem check17724 : FifthStrict.CornerKernel.rawCheck f17724 t17724 c17724.box = true := check_of_batch batchCheckOK 8 rfl
theorem area17724 : StrictCut c17724 := physical c17724 f17724 t17724 check17724
theorem check17763 : FifthStrict.CornerKernel.rawCheck f17763 t17763 c17763.box = true := check_of_batch batchCheckOK 9 rfl
theorem area17763 : StrictCut c17763 := physical c17763 f17763 t17763 check17763
theorem check17782 : FifthStrict.CornerKernel.rawCheck f17782 t17782 c17782.box = true := check_of_batch batchCheckOK 10 rfl
theorem area17782 : StrictCut c17782 := physical c17782 f17782 t17782 check17782
theorem check17783 : FifthStrict.CornerKernel.rawCheck f17783 t17783 c17783.box = true := check_of_batch batchCheckOK 11 rfl
theorem area17783 : StrictCut c17783 := physical c17783 f17783 t17783 check17783
theorem check17784 : FifthStrict.CornerKernel.rawCheck f17784 t17784 c17784.box = true := check_of_batch batchCheckOK 12 rfl
theorem area17784 : StrictCut c17784 := physical c17784 f17784 t17784 check17784
theorem check17785 : FifthStrict.CornerKernel.rawCheck f17785 t17785 c17785.box = true := check_of_batch batchCheckOK 13 rfl
theorem area17785 : StrictCut c17785 := physical c17785 f17785 t17785 check17785
theorem check17791 : FifthStrict.CornerKernel.rawCheck f17791 t17791 c17791.box = true := check_of_batch batchCheckOK 14 rfl
theorem area17791 : StrictCut c17791 := physical c17791 f17791 t17791 check17791
theorem check17793 : FifthStrict.CornerKernel.rawCheck f17793 t17793 c17793.box = true := check_of_batch batchCheckOK 15 rfl
theorem area17793 : StrictCut c17793 := physical c17793 f17793 t17793 check17793
theorem check17810 : FifthStrict.CornerKernel.rawCheck f17810 t17810 c17810.box = true := check_of_batch batchCheckOK 16 rfl
theorem area17810 : StrictCut c17810 := physical c17810 f17810 t17810 check17810
theorem check17817 : FifthStrict.CornerKernel.rawCheck f17817 t17817 c17817.box = true := check_of_batch batchCheckOK 17 rfl
theorem area17817 : StrictCut c17817 := physical c17817 f17817 t17817 check17817
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17669
  · exact area17675
  · exact area17679
  · exact area17693
  · exact area17694
  · exact area17695
  · exact area17701
  · exact area17718
  · exact area17724
  · exact area17763
  · exact area17782
  · exact area17783
  · exact area17784
  · exact area17785
  · exact area17791
  · exact area17793
  · exact area17810
  · exact area17817
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0294
