import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0668
def c27093 : Cut := ⟨27093,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f27093 : AnnotatedLeaf := [⟨⟨14078738823919926,[6, 2, 7, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨5483244019421555,[2, 7, 10, 1, 11, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨32789631842026496,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨9617201015629219,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10088778336930737,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t27093 : CornerProof.Search := .done
theorem check27093 : FifthStrict.CornerKernel.rawCheck f27093 t27093 c27093.box = true := by decide +kernel
theorem area27093 : StrictCut c27093 := physical c27093 f27093 t27093 check27093
def c27102 : Cut := ⟨27102,[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f27102 : AnnotatedLeaf := [⟨⟨30051425686532289,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨19650661674365762,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9581755380718804,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7085193069794096,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5688558226516981,[2, 1, 3, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t27102 : CornerProof.Search := .done
theorem check27102 : FifthStrict.CornerKernel.rawCheck f27102 t27102 c27102.box = true := by decide +kernel
theorem area27102 : StrictCut c27102 := physical c27102 f27102 t27102 check27102
def c27106 : Cut := ⟨27106,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-3229080932824647,-1076360310941549)]⟩
def f27106 : AnnotatedLeaf := [⟨⟨349492085278095,[4, 0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19926938848588086,[2, 7, 10, 1, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20319493560869564,[2, 7, 1, 11, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13887697208590780,[2, 7, 10, 1, 11, 8, 5, 4, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17573972334601409,[4, 0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t27106 : CornerProof.Search := .done
theorem check27106 : FifthStrict.CornerKernel.rawCheck f27106 t27106 c27106.box = true := by decide +kernel
theorem area27106 : StrictCut c27106 := physical c27106 f27106 t27106 check27106
def c27111 : Cut := ⟨27111,[(73100456770960552,74279496396298625),(345532300200639129,345753370130390018),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8341792409797002,-8072702332061615),(-16318180760227671,-14958332363542032),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f27111 : AnnotatedLeaf := [⟨⟨15824287129995012,[0, 9, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26544623545300799,[4, 0, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3899109191562258,[4, 0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6550807323110171,[4, 0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19238766847959693,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t27111 : CornerProof.Search := .done
theorem check27111 : FifthStrict.CornerKernel.rawCheck f27111 t27111 c27111.box = true := by decide +kernel
theorem area27111 : StrictCut c27111 := physical c27111 f27111 t27111 check27111
def c27112 : Cut := ⟨27112,[(73100456770960552,74279496396298625),(345532300200639129,345753370130390018),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(-8341792409797002,-8072702332061615),(-16318180760227671,-14958332363542032),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f27112 : AnnotatedLeaf := [⟨⟨15824287129995012,[0, 9, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26544623545300799,[4, 0, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3899109191562258,[4, 0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6550807323110171,[4, 0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19238766847959693,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,.terminal⟩]
def t27112 : CornerProof.Search := .done
theorem check27112 : FifthStrict.CornerKernel.rawCheck f27112 t27112 c27112.box = true := by decide +kernel
theorem area27112 : StrictCut c27112 := physical c27112 f27112 t27112 check27112
def c27113 : Cut := ⟨27113,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,10611356628042660),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f27113 : AnnotatedLeaf := [⟨⟨35303177479347597,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16610377690758387,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1006950329081356,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨929114148347150,[0, 6, 2, 7, 1, 11, 3, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18207974390393443,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.rotate 4 .terminal)⟩]
def t27113 : CornerProof.Search := .done
theorem check27113 : FifthStrict.CornerKernel.rawCheck f27113 t27113 c27113.box = true := by decide +kernel
theorem area27113 : StrictCut c27113 := physical c27113 f27113 t27113 check27113
def c27118 : Cut := ⟨27118,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f27118 : AnnotatedLeaf := [⟨⟨2475458589661496,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13216473311411769,[2, 7, 1, 11, 3, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨35744234842438585,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11709944943170356,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8911482351245727,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩]
def t27118 : CornerProof.Search := .done
theorem check27118 : FifthStrict.CornerKernel.rawCheck f27118 t27118 c27118.box = true := by decide +kernel
theorem area27118 : StrictCut c27118 := physical c27118 f27118 t27118 check27118
def c27153 : Cut := ⟨27153,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-14278408165199213,-13598483966856393),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f27153 : AnnotatedLeaf := [⟨⟨9895459279179888,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨39649416907816355,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2979913485783966,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2639077678936811,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16893726686210914,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t27153 : CornerProof.Search := .done
theorem check27153 : FifthStrict.CornerKernel.rawCheck f27153 t27153 c27153.box = true := by decide +kernel
theorem area27153 : StrictCut c27153 := physical c27153 f27153 t27153 check27153
def c27156 : Cut := ⟨27156,[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f27156 : AnnotatedLeaf := [⟨⟨38389286706056175,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨64554020597976,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 0 3 true (.side 10 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal)))⟩,⟨⟨14181211351940511,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6818615496247624,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨12603926463085648,[0, 9, 6, 2, 7, 1, 8, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩]
def t27156 : CornerProof.Search := .done
theorem check27156 : FifthStrict.CornerKernel.rawCheck f27156 t27156 c27156.box = true := by decide +kernel
theorem area27156 : StrictCut c27156 := physical c27156 f27156 t27156 check27156
def c27158 : Cut := ⟨27158,[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-14958332363542032,-14278408165199213),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f27158 : AnnotatedLeaf := [⟨⟨4992162436796227,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37462437111716854,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2684805569589391,[6, 2, 7, 10, 1, 11, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18398694845025962,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8519494074799499,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t27158 : CornerProof.Search := .done
theorem check27158 : FifthStrict.CornerKernel.rawCheck f27158 t27158 c27158.box = true := by decide +kernel
theorem area27158 : StrictCut c27158 := physical c27158 f27158 t27158 check27158
def c27159 : Cut := ⟨27159,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-14958332363542032,-14278408165199213),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f27159 : AnnotatedLeaf := [⟨⟨3317589848724594,[0, 9, 6, 2, 1, 3, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15957181565627694,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨2983948056567882,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26714317062875575,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23084557504132188,[0, 9, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27159 : CornerProof.Search := .done
theorem check27159 : FifthStrict.CornerKernel.rawCheck f27159 t27159 c27159.box = true := by decide +kernel
theorem area27159 : StrictCut c27159 := physical c27159 f27159 t27159 check27159
def c27161 : Cut := ⟨27161,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-14958332363542032,-14278408165199213),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f27161 : AnnotatedLeaf := [⟨⟨3317589848724594,[0, 9, 6, 2, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15957181565627694,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2983948056567882,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26714317062875575,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23084557504132188,[0, 9, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27161 : CornerProof.Search := .done
theorem check27161 : FifthStrict.CornerKernel.rawCheck f27161 t27161 c27161.box = true := by decide +kernel
theorem area27161 : StrictCut c27161 := physical c27161 f27161 t27161 check27161
def c27163 : Cut := ⟨27163,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-14278408165199213,-13938446066027803),(-8610882487532389,-8072702332061615),(-14618370264370623,-14278408165199213),(-10225422953944712,-9956332876209325),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f27163 : AnnotatedLeaf := [⟨⟨3317589848724594,[0, 9, 6, 2, 1, 3, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15957181565627694,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨2983948056567882,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26714317062875575,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23084557504132188,[0, 9, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27163 : CornerProof.Search := .done
theorem check27163 : FifthStrict.CornerKernel.rawCheck f27163 t27163 c27163.box = true := by decide +kernel
theorem area27163 : StrictCut c27163 := physical c27163 f27163 t27163 check27163
def c27200 : Cut := ⟨27200,[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,7074237752028440),(-10198862975142295,-9858900875970885),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-4079545190056918,0),(-2152720621883098,0)]⟩
def f27200 : AnnotatedLeaf := [⟨⟨36313855203653348,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨331941017098277,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18127960124764253,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14823520855691584,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨2460316836720472,[0, 6, 2, 7, 1, 4]⟩,.terminal⟩]
def t27200 : CornerProof.Search := .done
theorem check27200 : FifthStrict.CornerKernel.rawCheck f27200 t27200 c27200.box = true := by decide +kernel
theorem area27200 : StrictCut c27200 := physical c27200 f27200 t27200 check27200
def c27201 : Cut := ⟨27201,[(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(0,7074237752028440),(-10878787173485114,-10198862975142295),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-4079545190056918,0),(-2152720621883098,0)]⟩
def f27201 : AnnotatedLeaf := [⟨⟨36313855203653348,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨331941017098277,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18127960124764253,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14823520855691584,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨2460316836720472,[0, 6, 2, 7, 1, 4]⟩,.terminal⟩]
def t27201 : CornerProof.Search := .done
theorem check27201 : FifthStrict.CornerKernel.rawCheck f27201 t27201 c27201.box = true := by decide +kernel
theorem area27201 : StrictCut c27201 := physical c27201 f27201 t27201 check27201
def c27202 : Cut := ⟨27202,[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(1768559438007110,7074237752028440),(-8499052479285246,-8159090380113836),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f27202 : AnnotatedLeaf := [⟨⟨6370582921740405,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18997713227142959,[6, 2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4880492045127077,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11714991989462016,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30093813854455476,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t27202 : CornerProof.Search := .done
theorem check27202 : FifthStrict.CornerKernel.rawCheck f27202 t27202 c27202.box = true := by decide +kernel
theorem area27202 : StrictCut c27202 := physical c27202 f27202 t27202 check27202
def c27203 : Cut := ⟨27203,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-8072702332061615),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f27203 : AnnotatedLeaf := [⟨⟨4157768279884541,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3820529660867428,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17952876942718622,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27150412864148751,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18976006290308591,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t27203 : CornerProof.Search := .done
theorem check27203 : FifthStrict.CornerKernel.rawCheck f27203 t27203 c27203.box = true := by decide +kernel
theorem area27203 : StrictCut c27203 := physical c27203 f27203 t27203 check27203
def c27205 : Cut := ⟨27205,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8610882487532389,-8072702332061615),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f27205 : AnnotatedLeaf := [⟨⟨4157768279884541,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3820529660867428,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨17952876942718622,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27150412864148751,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18976006290308591,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t27205 : CornerProof.Search := .done
theorem check27205 : FifthStrict.CornerKernel.rawCheck f27205 t27205 c27205.box = true := by decide +kernel
theorem area27205 : StrictCut c27205 := physical c27205 f27205 t27205 check27205
def cuts : List Cut := [c27093,c27102,c27106,c27111,c27112,c27113,c27118,c27153,c27156,c27158,c27159,c27161,c27163,c27200,c27201,c27202,c27203,c27205]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27093
  · exact area27102
  · exact area27106
  · exact area27111
  · exact area27112
  · exact area27113
  · exact area27118
  · exact area27153
  · exact area27156
  · exact area27158
  · exact area27159
  · exact area27161
  · exact area27163
  · exact area27200
  · exact area27201
  · exact area27202
  · exact area27203
  · exact area27205
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0668
