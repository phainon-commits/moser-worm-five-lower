import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0652
def c19692 : Cut := ⟨19692,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-16318180760227671,-15638256561884852),(-10763603109415486,-9687242798473938),(-4079545190056918,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f19692 : AnnotatedLeaf := [⟨⟨17204711447367079,[4, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨31170608281230495,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2001938879377695,[0, 6, 2, 10, 1, 11, 12, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13933906792964674,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7746428636987991,[0, 9, 6, 2, 1, 12, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t19692 : CornerProof.Search := .done
theorem check19692 : FifthStrict.CornerKernel.rawCheck f19692 t19692 c19692.box = true := by decide +kernel
theorem area19692 : StrictCut c19692 := physical c19692 f19692 t19692 check19692
def c19697 : Cut := ⟨19697,[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f19697 : AnnotatedLeaf := [⟨⟨13818958240865227,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4281725796813345,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5414071256575007,[0, 6, 2, 10, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨1697966228471610,[0, 6, 2, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨46844872515202745,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩]
def t19697 : CornerProof.Search := .done
theorem check19697 : FifthStrict.CornerKernel.rawCheck f19697 t19697 c19697.box = true := by decide +kernel
theorem area19697 : StrictCut c19697 := physical c19697 f19697 t19697 check19697
def c19703 : Cut := ⟨19703,[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f19703 : AnnotatedLeaf := [⟨⟨10260609325631777,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨30350469097302926,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14620218424564103,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨4682062941141975,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12144234249287152,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t19703 : CornerProof.Search := .done
theorem check19703 : FifthStrict.CornerKernel.rawCheck f19703 t19703 c19703.box = true := by decide +kernel
theorem area19703 : StrictCut c19703 := physical c19703 f19703 t19703 check19703
def c19705 : Cut := ⟨19705,[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(1768559438007110,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-9518938776799475,-8159090380113836),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f19705 : AnnotatedLeaf := [⟨⟨17266011436280608,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1373726292980576,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨10724249575007611,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15451696334429712,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨27241910399229426,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t19705 : CornerProof.Search := .done
theorem check19705 : FifthStrict.CornerKernel.rawCheck f19705 t19705 c19705.box = true := by decide +kernel
theorem area19705 : StrictCut c19705 := physical c19705 f19705 t19705 check19705
def c19706 : Cut := ⟨19706,[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(1768559438007110,7074237752028440),(-8839014578456656,-8499052479285246),(-8072702332061615,-7534522176590841),(-9518938776799475,-8159090380113836),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f19706 : AnnotatedLeaf := [⟨⟨17266011436280608,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1373726292980576,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨10724249575007611,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15451696334429712,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨27241910399229426,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t19706 : CornerProof.Search := .done
theorem check19706 : FifthStrict.CornerKernel.rawCheck f19706 t19706 c19706.box = true := by decide +kernel
theorem area19706 : StrictCut c19706 := physical c19706 f19706 t19706 check19706
def c19707 : Cut := ⟨19707,[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(1768559438007110,7074237752028440),(-8499052479285246,-8159090380113836),(-8072702332061615,-7534522176590841),(-9518938776799475,-8159090380113836),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f19707 : AnnotatedLeaf := [⟨⟨17266011436280608,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1373726292980576,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨10724249575007611,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15451696334429712,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨27241910399229426,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t19707 : CornerProof.Search := .done
theorem check19707 : FifthStrict.CornerKernel.rawCheck f19707 t19707 c19707.box = true := by decide +kernel
theorem area19707 : StrictCut c19707 := physical c19707 f19707 t19707 check19707
def c19709 : Cut := ⟨19709,[(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,7074237752028440),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,0),(-3229080932824647,0)]⟩
def f19709 : AnnotatedLeaf := [⟨⟨14750625231834995,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22359124400596151,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6033775567086371,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18587313956101147,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10326754882309269,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t19709 : CornerProof.Search := .done
theorem check19709 : FifthStrict.CornerKernel.rawCheck f19709 t19709 c19709.box = true := by decide +kernel
theorem area19709 : StrictCut c19709 := physical c19709 f19709 t19709 check19709
def c19716 : Cut := ⟨19716,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-7534522176590841,-6996342021120067),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f19716 : AnnotatedLeaf := [⟨⟨14204960295751353,[0, 9, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9013585133826236,[0, 9, 6, 2, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14236599632340263,[6, 2, 10, 1, 11, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨28576590022518547,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6025858953491535,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t19716 : CornerProof.Search := .done
theorem check19716 : FifthStrict.CornerKernel.rawCheck f19716 t19716 c19716.box = true := by decide +kernel
theorem area19716 : StrictCut c19716 := physical c19716 f19716 t19716 check19716
def c19720 : Cut := ⟨19720,[(71331897332953441,71921417145622478),(343542670832881130,343984810692382908),(1768559438007110,7074237752028440),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-8879972565267777,-8610882487532389),(-2719696793371279,-679924198342820),(-2152720621883098,-160191237305717)]⟩
def f19720 : AnnotatedLeaf := [⟨⟨4661804592434753,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11070378361013608,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9079448008496454,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15466715427403510,[6, 2, 7, 10, 1, 11, 3, 5, 4, 12, 0]⟩,.terminal⟩,⟨⟨31779247648579609,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def t19720 : CornerProof.Search := .done
theorem check19720 : FifthStrict.CornerKernel.rawCheck f19720 t19720 c19720.box = true := by decide +kernel
theorem area19720 : StrictCut c19720 := physical c19720 f19720 t19720 check19720
def c19729 : Cut := ⟨19729,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f19729 : AnnotatedLeaf := [⟨⟨4204831332493895,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18604345489027952,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12627733499522245,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27259753877125850,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9360929839757992,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t19729 : CornerProof.Search := .done
theorem check19729 : FifthStrict.CornerKernel.rawCheck f19729 t19729 c19729.box = true := by decide +kernel
theorem area19729 : StrictCut c19729 := physical c19729 f19729 t19729 check19729
def c19807 : Cut := ⟨19807,[(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-6727251943384680,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f19807 : AnnotatedLeaf := [⟨⟨7566796412672457,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3092913409140797,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨25126601575767663,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13207557035624230,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23063725604722786,[2, 7, 10, 1, 8, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t19807 : CornerProof.Search := .done
theorem check19807 : FifthStrict.CornerKernel.rawCheck f19807 t19807 c19807.box = true := by decide +kernel
theorem area19807 : StrictCut c19807 := physical c19807 f19807 t19807 check19807
def c19818 : Cut := ⟨19818,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(0,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f19818 : AnnotatedLeaf := [⟨⟨5545657569188635,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨18268815066997863,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31528232025108785,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2525269479928666,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14189619896703985,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t19818 : CornerProof.Search := .done
theorem check19818 : FifthStrict.CornerKernel.rawCheck f19818 t19818 c19818.box = true := by decide +kernel
theorem area19818 : StrictCut c19818 := physical c19818 f19818 t19818 check19818
def c19819 : Cut := ⟨19819,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,0),(-8610882487532389,0),(0,1359848396685639),(0,2152720621883097)]⟩
def f19819 : AnnotatedLeaf := [⟨⟨15131358823756957,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13995823735727551,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13987897688613755,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11497487510952817,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17445026278876853,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def t19819 : CornerProof.Search := .done
theorem check19819 : FifthStrict.CornerKernel.rawCheck f19819 t19819 c19819.box = true := by decide +kernel
theorem area19819 : StrictCut c19819 := physical c19819 f19819 t19819 check19819
def c19820 : Cut := ⟨19820,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f19820 : AnnotatedLeaf := [⟨⟨7295815190677360,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16791851083197464,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨283374847518434,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨34786234172777915,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12900318743756760,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t19820 : CornerProof.Search := .done
theorem check19820 : FifthStrict.CornerKernel.rawCheck f19820 t19820 c19820.box = true := by decide +kernel
theorem area19820 : StrictCut c19820 := physical c19820 f19820 t19820 check19820
def c19855 : Cut := ⟨19855,[(67794778456939221,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19855 : AnnotatedLeaf := [⟨⟨4253991977507925,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9772711319568639,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13885078995911412,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29531864420727381,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14613947324212576,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19855 : CornerProof.Search := .done
theorem check19855 : FifthStrict.CornerKernel.rawCheck f19855 t19855 c19855.box = true := by decide +kernel
theorem area19855 : StrictCut c19855 := physical c19855 f19855 t19855 check19855
def c19865 : Cut := ⟨19865,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(6189958033024885,7074237752028440),(11558711371827932,12238635570170752),(-9687242798473938,-8610882487532389),(5099431487571146,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f19865 : AnnotatedLeaf := [⟨⟨16882661361061535,[0, 6, 2, 10, 1, 11, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8950652057819728,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8789693767425476,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24406458629470958,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal)))⟩,⟨⟨13028128222150237,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t19865 : CornerProof.Search := .done
theorem check19865 : FifthStrict.CornerKernel.rawCheck f19865 t19865 c19865.box = true := by decide +kernel
theorem area19865 : StrictCut c19865 := physical c19865 f19865 t19865 check19865
def c19877 : Cut := ⟨19877,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,14148475504056880),(0,679924198342819),(-8610882487532389,-8072702332061615),(-3399620991714099,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-1076360310941549)]⟩
def f19877 : AnnotatedLeaf := [⟨⟨12850976559912054,[0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12155335502126894,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨622665666244946,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14110721933210909,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨32317894376433132,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t19877 : CornerProof.Search := .done
theorem check19877 : FifthStrict.CornerKernel.rawCheck f19877 t19877 c19877.box = true := by decide +kernel
theorem area19877 : StrictCut c19877 := physical c19877 f19877 t19877 check19877
def c19912 : Cut := ⟨19912,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,14148475504056880),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f19912 : AnnotatedLeaf := [⟨⟨596810969781238,[0, 9, 6, 2, 3, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38592753860843627,[0, 6, 2, 7, 3, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨657857082586260,[0, 9, 2, 7, 3, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨614739475638627,[0, 9, 6, 2, 10, 3, 8, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31595432649078180,[0, 9, 6, 2, 7, 10, 3, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t19912 : CornerProof.Search := .done
theorem check19912 : FifthStrict.CornerKernel.rawCheck f19912 t19912 c19912.box = true := by decide +kernel
theorem area19912 : StrictCut c19912 := physical c19912 f19912 t19912 check19912
def cuts : List Cut := [c19692,c19697,c19703,c19705,c19706,c19707,c19709,c19716,c19720,c19729,c19807,c19818,c19819,c19820,c19855,c19865,c19877,c19912]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19692
  · exact area19697
  · exact area19703
  · exact area19705
  · exact area19706
  · exact area19707
  · exact area19709
  · exact area19716
  · exact area19720
  · exact area19729
  · exact area19807
  · exact area19818
  · exact area19819
  · exact area19820
  · exact area19855
  · exact area19865
  · exact area19877
  · exact area19912
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0652
