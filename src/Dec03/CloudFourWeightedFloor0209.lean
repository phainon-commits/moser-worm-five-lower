import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0209
def c4593 : Cut := ⟨4593,[(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9552697759606245),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f4593 : AnnotatedLeaf := [⟨⟨6560919957915048,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨20997693871347018,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨44498980208665868,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4593 : CornerProof.Search := .done
def c4594 : Cut := ⟨4594,[(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9552697759606245),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f4594 : AnnotatedLeaf := [⟨⟨6560919957915048,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨20997693871347018,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨44498980208665868,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4594 : CornerProof.Search := .done
def c4611 : Cut := ⟨4611,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9627974706801800),(-4079545190056918,-2719696793371279),(-2152720621883098,-1041823106119169)]⟩
def f4611 : AnnotatedLeaf := [⟨⟨28097804952777193,[0, 6, 2, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨7091969437995017,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨36867819647155724,[2, 10, 1, 4, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩]
def t4611 : CornerProof.Search := .done
def c4613 : Cut := ⟨4613,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8997549301747432),(-5439393586742557,-4079545190056918),(-2152720621883098,-370098611617903)]⟩
def f4613 : AnnotatedLeaf := [⟨⟨8096566502073716,[0, 9, 6, 2, 7, 1, 12]⟩,.terminal⟩,⟨⟨34567648328658701,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29393379207195517,[2, 7, 1, 4, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩]
def t4613 : CornerProof.Search := .done
def c4615 : Cut := ⟨4615,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8814505719068526),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f4615 : AnnotatedLeaf := [⟨⟨23822289804275703,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨20002435319243880,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28232868914408351,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t4615 : CornerProof.Search := .done
def c4618 : Cut := ⟨4618,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8625141964816553),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f4618 : AnnotatedLeaf := [⟨⟨6538429132029577,[6, 2, 7, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨25918453022977636,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨39600711882920722,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t4618 : CornerProof.Search := .done
def c4619 : Cut := ⟨4619,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f4619 : AnnotatedLeaf := [⟨⟨10288142027910511,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨3728575239553901,[2, 7, 1, 12, 0, 9, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨58040876770463522,[2, 7, 1, 8, 5, 4, 0, 9, 6]⟩,(.rotate 8 .terminal)⟩]
def t4619 : CornerProof.Search := .done
def c4620 : Cut := ⟨4620,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4620 : AnnotatedLeaf := [⟨⟨15021247974595569,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨9416289239299134,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨47620056824033231,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4620 : CornerProof.Search := .done
def c4642 : Cut := ⟨4642,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f4642 : AnnotatedLeaf := [⟨⟨37350894982565091,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨8679263126661748,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨26027435928701095,[6, 2, 7, 10, 1, 5, 4, 0, 9]⟩,.terminal⟩]
def t4642 : CornerProof.Search := .done
def c4646 : Cut := ⟨4646,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4646 : AnnotatedLeaf := [⟨⟨20211230628707279,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨26394941115451979,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25451422293768676,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t4646 : CornerProof.Search := .done
def c4647 : Cut := ⟨4647,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4647 : AnnotatedLeaf := [⟨⟨19025735776945963,[2, 7, 10, 1, 12, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨17812441825980754,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35219416435001217,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t4647 : CornerProof.Search := .done
def c4649 : Cut := ⟨4649,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4649 : AnnotatedLeaf := [⟨⟨20211230628707279,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨26394941115451979,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25451422293768676,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t4649 : CornerProof.Search := .done
def c4651 : Cut := ⟨4651,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4651 : AnnotatedLeaf := [⟨⟨19025735776945963,[2, 7, 10, 1, 12, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨17812441825980754,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35219416435001217,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t4651 : CornerProof.Search := .done
def c4665 : Cut := ⟨4665,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4665 : AnnotatedLeaf := [⟨⟨2335719096508135,[0, 9, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14807665302699479,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨54914209638720321,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t4665 : CornerProof.Search := .done
def c4676 : Cut := ⟨4676,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f4676 : AnnotatedLeaf := [⟨⟨1361473835863149,[0, 6, 2, 7, 10, 11, 4]⟩,.terminal⟩,⟨⟨36228446490361696,[0, 6, 2, 7, 10, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨34467673711703089,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t4676 : CornerProof.Search := .done
def c4691 : Cut := ⟨4691,[(71067360526655314,71355590902807024),(344604553604916212,344869090411386463),(3597886077638097,3886116453789807),(-13935491528299065,-13647261152147355),(-7623028441388459,-7534522176590841),(-14361341137461124,-14073110761309414),(-9687242798473938,-9106757289762995),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4691 : AnnotatedLeaf := [⟨⟨43848951967499046,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨11296205935050130,[2, 7, 10, 1, 11, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨16912436135378759,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 6 .terminal)⟩]
def t4691 : CornerProof.Search := .done
def c4692 : Cut := ⟨4692,[(71067360526655314,71355590902807024),(344604553604916212,344869090411386463),(3597886077638097,3886116453789807),(-13935491528299065,-13647261152147355),(-7623028441388459,-7534522176590841),(-14361341137461124,-14073110761309414),(-9106757289762995,-8818526913611285),(-4079545190056918,-3417015353110497),(-2152720621883098,-1076360310941549)]⟩
def f4692 : AnnotatedLeaf := [⟨⟨2921016775971588,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨45595950288538957,[12, 0, 9, 6, 2, 7, 1, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨23540626973417390,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩]
def t4692 : CornerProof.Search := .done
def c4709 : Cut := ⟨4709,[(0,1179039625338073),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8341792409797000,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f4709 : AnnotatedLeaf := [⟨⟨14271119989922237,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨7516486737263898,[0, 8, 5, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 8 true) (.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨50269987310741799,[0, 9, 8, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t4709 : CornerProof.Search := .done
def cuts : List Cut := [c4593,c4594,c4611,c4613,c4615,c4618,c4619,c4620,c4642,c4646,c4647,c4649,c4651,c4665,c4676,c4691,c4692,c4709]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4593,t4593,c4593.box),(f4594,t4594,c4594.box),(f4611,t4611,c4611.box),(f4613,t4613,c4613.box),(f4615,t4615,c4615.box),(f4618,t4618,c4618.box),(f4619,t4619,c4619.box),(f4620,t4620,c4620.box),(f4642,t4642,c4642.box),(f4646,t4646,c4646.box),(f4647,t4647,c4647.box),(f4649,t4649,c4649.box),(f4651,t4651,c4651.box),(f4665,t4665,c4665.box),(f4676,t4676,c4676.box),(f4691,t4691,c4691.box),(f4692,t4692,c4692.box),(f4709,t4709,c4709.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4593 : FifthStrict.CornerKernel.rawCheck f4593 t4593 c4593.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4593 : StrictCut c4593 := physical c4593 f4593 t4593 check4593
theorem check4594 : FifthStrict.CornerKernel.rawCheck f4594 t4594 c4594.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4594 : StrictCut c4594 := physical c4594 f4594 t4594 check4594
theorem check4611 : FifthStrict.CornerKernel.rawCheck f4611 t4611 c4611.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4611 : StrictCut c4611 := physical c4611 f4611 t4611 check4611
theorem check4613 : FifthStrict.CornerKernel.rawCheck f4613 t4613 c4613.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4613 : StrictCut c4613 := physical c4613 f4613 t4613 check4613
theorem check4615 : FifthStrict.CornerKernel.rawCheck f4615 t4615 c4615.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4615 : StrictCut c4615 := physical c4615 f4615 t4615 check4615
theorem check4618 : FifthStrict.CornerKernel.rawCheck f4618 t4618 c4618.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4618 : StrictCut c4618 := physical c4618 f4618 t4618 check4618
theorem check4619 : FifthStrict.CornerKernel.rawCheck f4619 t4619 c4619.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4619 : StrictCut c4619 := physical c4619 f4619 t4619 check4619
theorem check4620 : FifthStrict.CornerKernel.rawCheck f4620 t4620 c4620.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4620 : StrictCut c4620 := physical c4620 f4620 t4620 check4620
theorem check4642 : FifthStrict.CornerKernel.rawCheck f4642 t4642 c4642.box = true := check_of_batch batchCheckOK 8 rfl
theorem area4642 : StrictCut c4642 := physical c4642 f4642 t4642 check4642
theorem check4646 : FifthStrict.CornerKernel.rawCheck f4646 t4646 c4646.box = true := check_of_batch batchCheckOK 9 rfl
theorem area4646 : StrictCut c4646 := physical c4646 f4646 t4646 check4646
theorem check4647 : FifthStrict.CornerKernel.rawCheck f4647 t4647 c4647.box = true := check_of_batch batchCheckOK 10 rfl
theorem area4647 : StrictCut c4647 := physical c4647 f4647 t4647 check4647
theorem check4649 : FifthStrict.CornerKernel.rawCheck f4649 t4649 c4649.box = true := check_of_batch batchCheckOK 11 rfl
theorem area4649 : StrictCut c4649 := physical c4649 f4649 t4649 check4649
theorem check4651 : FifthStrict.CornerKernel.rawCheck f4651 t4651 c4651.box = true := check_of_batch batchCheckOK 12 rfl
theorem area4651 : StrictCut c4651 := physical c4651 f4651 t4651 check4651
theorem check4665 : FifthStrict.CornerKernel.rawCheck f4665 t4665 c4665.box = true := check_of_batch batchCheckOK 13 rfl
theorem area4665 : StrictCut c4665 := physical c4665 f4665 t4665 check4665
theorem check4676 : FifthStrict.CornerKernel.rawCheck f4676 t4676 c4676.box = true := check_of_batch batchCheckOK 14 rfl
theorem area4676 : StrictCut c4676 := physical c4676 f4676 t4676 check4676
theorem check4691 : FifthStrict.CornerKernel.rawCheck f4691 t4691 c4691.box = true := check_of_batch batchCheckOK 15 rfl
theorem area4691 : StrictCut c4691 := physical c4691 f4691 t4691 check4691
theorem check4692 : FifthStrict.CornerKernel.rawCheck f4692 t4692 c4692.box = true := check_of_batch batchCheckOK 16 rfl
theorem area4692 : StrictCut c4692 := physical c4692 f4692 t4692 check4692
theorem check4709 : FifthStrict.CornerKernel.rawCheck f4709 t4709 c4709.box = true := check_of_batch batchCheckOK 17 rfl
theorem area4709 : StrictCut c4709 := physical c4709 f4709 t4709 check4709
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4593
  · exact area4594
  · exact area4611
  · exact area4613
  · exact area4615
  · exact area4618
  · exact area4619
  · exact area4620
  · exact area4642
  · exact area4646
  · exact area4647
  · exact area4649
  · exact area4651
  · exact area4665
  · exact area4676
  · exact area4691
  · exact area4692
  · exact area4709
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0209
