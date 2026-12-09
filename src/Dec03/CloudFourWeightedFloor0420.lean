import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0420
def c4632 : Cut := ⟨4632,[(70742377520284405,73100456770960552),(344426950551884685,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-7803612254326228,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f4632 : AnnotatedLeaf := [⟨⟨29241763213261663,[6, 2, 7, 10, 1, 11, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19780995631409082,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨17604556675987649,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5430278517269540,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4632 : CornerProof.Search := .done
def c4633 : Cut := ⟨4633,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f4633 : AnnotatedLeaf := [⟨⟨10633650625275002,[6, 2, 7, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨57666988794090352,[6, 2, 7, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1360469785347825,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2396484833214755,[12, 0, 9, 6, 2, 1, 3]⟩,(.rotate 4 .terminal)⟩]
def t4633 : CornerProof.Search := .done
def c4653 : Cut := ⟨4653,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9149062643003164,-8879972565267777),(-4079545190056918,-2719696793371279),(-11032693187150874,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4653 : AnnotatedLeaf := [⟨⟨19459953541581824,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨14372065833697940,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17156354549961659,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21069220112686511,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t4653 : CornerProof.Search := .done
def c4656 : Cut := ⟨4656,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4656 : AnnotatedLeaf := [⟨⟨13847730477905374,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19282090703023553,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6474019010382484,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨32453753846616522,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t4656 : CornerProof.Search := .done
def c4657 : Cut := ⟨4657,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4657 : AnnotatedLeaf := [⟨⟨13847730477905374,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19282090703023553,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6474019010382484,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨32453753846616522,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t4657 : CornerProof.Search := .done
def c4658 : Cut := ⟨4658,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4658 : AnnotatedLeaf := [⟨⟨13847730477905374,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19282090703023553,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6474019010382484,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨32453753846616522,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t4658 : CornerProof.Search := .done
def c4659 : Cut := ⟨4659,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4659 : AnnotatedLeaf := [⟨⟨13847730477905374,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19282090703023553,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6474019010382484,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨32453753846616522,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t4659 : CornerProof.Search := .done
def c4660 : Cut := ⟨4660,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4660 : AnnotatedLeaf := [⟨⟨13847730477905374,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19282090703023553,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6474019010382484,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨32453753846616522,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t4660 : CornerProof.Search := .done
def c4661 : Cut := ⟨4661,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4661 : AnnotatedLeaf := [⟨⟨15654971167498677,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1840555451180559,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨38320604577953360,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16241462841295338,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t4661 : CornerProof.Search := .done
def c4663 : Cut := ⟨4663,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4663 : AnnotatedLeaf := [⟨⟨15654971167498677,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1840555451180559,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨38320604577953360,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16241462841295338,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t4663 : CornerProof.Search := .done
def c4667 : Cut := ⟨4667,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4667 : AnnotatedLeaf := [⟨⟨13847730477905374,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19282090703023553,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6474019010382484,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨32453753846616522,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t4667 : CornerProof.Search := .done
def c4669 : Cut := ⟨4669,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4669 : AnnotatedLeaf := [⟨⟨13847730477905374,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19282090703023553,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6474019010382484,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨32453753846616522,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t4669 : CornerProof.Search := .done
def c4671 : Cut := ⟨4671,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4671 : AnnotatedLeaf := [⟨⟨13847730477905374,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19282090703023553,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6474019010382484,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨32453753846616522,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t4671 : CornerProof.Search := .done
def c4673 : Cut := ⟨4673,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4673 : AnnotatedLeaf := [⟨⟨13847730477905374,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19282090703023553,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6474019010382484,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨32453753846616522,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t4673 : CornerProof.Search := .done
def c4675 : Cut := ⟨4675,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4675 : AnnotatedLeaf := [⟨⟨13847730477905374,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19282090703023553,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6474019010382484,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨32453753846616522,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t4675 : CornerProof.Search := .done
def c4682 : Cut := ⟨4682,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4682 : AnnotatedLeaf := [⟨⟨13847730477905374,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19282090703023553,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6474019010382484,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨32453753846616522,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t4682 : CornerProof.Search := .done
def c4683 : Cut := ⟨4683,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4683 : AnnotatedLeaf := [⟨⟨13847730477905374,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19282090703023553,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6474019010382484,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨32453753846616522,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t4683 : CornerProof.Search := .done
def c4687 : Cut := ⟨4687,[(71067360526655314,71355590902807024),(344604553604916212,344869090411386463),(3597886077638097,3886116453789807),(-14958332363542032,-13935491528299065),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f4687 : AnnotatedLeaf := [⟨⟨11356243014009595,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13302346697608551,[0, 6, 2, 10, 1, 11, 12]⟩,.terminal⟩,⟨⟨11446262764711308,[0, 6, 2, 7, 10, 1, 11, 12]⟩,.terminal⟩,⟨⟨35952741561598480,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4687 : CornerProof.Search := .done
def cuts : List Cut := [c4632,c4633,c4653,c4656,c4657,c4658,c4659,c4660,c4661,c4663,c4667,c4669,c4671,c4673,c4675,c4682,c4683,c4687]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4632,t4632,c4632.box),(f4633,t4633,c4633.box),(f4653,t4653,c4653.box),(f4656,t4656,c4656.box),(f4657,t4657,c4657.box),(f4658,t4658,c4658.box),(f4659,t4659,c4659.box),(f4660,t4660,c4660.box),(f4661,t4661,c4661.box),(f4663,t4663,c4663.box),(f4667,t4667,c4667.box),(f4669,t4669,c4669.box),(f4671,t4671,c4671.box),(f4673,t4673,c4673.box),(f4675,t4675,c4675.box),(f4682,t4682,c4682.box),(f4683,t4683,c4683.box),(f4687,t4687,c4687.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4632 : FifthStrict.CornerKernel.rawCheck f4632 t4632 c4632.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4632 : StrictCut c4632 := physical c4632 f4632 t4632 check4632
theorem check4633 : FifthStrict.CornerKernel.rawCheck f4633 t4633 c4633.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4633 : StrictCut c4633 := physical c4633 f4633 t4633 check4633
theorem check4653 : FifthStrict.CornerKernel.rawCheck f4653 t4653 c4653.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4653 : StrictCut c4653 := physical c4653 f4653 t4653 check4653
theorem check4656 : FifthStrict.CornerKernel.rawCheck f4656 t4656 c4656.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4656 : StrictCut c4656 := physical c4656 f4656 t4656 check4656
theorem check4657 : FifthStrict.CornerKernel.rawCheck f4657 t4657 c4657.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4657 : StrictCut c4657 := physical c4657 f4657 t4657 check4657
theorem check4658 : FifthStrict.CornerKernel.rawCheck f4658 t4658 c4658.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4658 : StrictCut c4658 := physical c4658 f4658 t4658 check4658
theorem check4659 : FifthStrict.CornerKernel.rawCheck f4659 t4659 c4659.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4659 : StrictCut c4659 := physical c4659 f4659 t4659 check4659
theorem check4660 : FifthStrict.CornerKernel.rawCheck f4660 t4660 c4660.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4660 : StrictCut c4660 := physical c4660 f4660 t4660 check4660
theorem check4661 : FifthStrict.CornerKernel.rawCheck f4661 t4661 c4661.box = true := check_of_batch batchCheckOK 8 rfl
theorem area4661 : StrictCut c4661 := physical c4661 f4661 t4661 check4661
theorem check4663 : FifthStrict.CornerKernel.rawCheck f4663 t4663 c4663.box = true := check_of_batch batchCheckOK 9 rfl
theorem area4663 : StrictCut c4663 := physical c4663 f4663 t4663 check4663
theorem check4667 : FifthStrict.CornerKernel.rawCheck f4667 t4667 c4667.box = true := check_of_batch batchCheckOK 10 rfl
theorem area4667 : StrictCut c4667 := physical c4667 f4667 t4667 check4667
theorem check4669 : FifthStrict.CornerKernel.rawCheck f4669 t4669 c4669.box = true := check_of_batch batchCheckOK 11 rfl
theorem area4669 : StrictCut c4669 := physical c4669 f4669 t4669 check4669
theorem check4671 : FifthStrict.CornerKernel.rawCheck f4671 t4671 c4671.box = true := check_of_batch batchCheckOK 12 rfl
theorem area4671 : StrictCut c4671 := physical c4671 f4671 t4671 check4671
theorem check4673 : FifthStrict.CornerKernel.rawCheck f4673 t4673 c4673.box = true := check_of_batch batchCheckOK 13 rfl
theorem area4673 : StrictCut c4673 := physical c4673 f4673 t4673 check4673
theorem check4675 : FifthStrict.CornerKernel.rawCheck f4675 t4675 c4675.box = true := check_of_batch batchCheckOK 14 rfl
theorem area4675 : StrictCut c4675 := physical c4675 f4675 t4675 check4675
theorem check4682 : FifthStrict.CornerKernel.rawCheck f4682 t4682 c4682.box = true := check_of_batch batchCheckOK 15 rfl
theorem area4682 : StrictCut c4682 := physical c4682 f4682 t4682 check4682
theorem check4683 : FifthStrict.CornerKernel.rawCheck f4683 t4683 c4683.box = true := check_of_batch batchCheckOK 16 rfl
theorem area4683 : StrictCut c4683 := physical c4683 f4683 t4683 check4683
theorem check4687 : FifthStrict.CornerKernel.rawCheck f4687 t4687 c4687.box = true := check_of_batch batchCheckOK 17 rfl
theorem area4687 : StrictCut c4687 := physical c4687 f4687 t4687 check4687
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4632
  · exact area4633
  · exact area4653
  · exact area4656
  · exact area4657
  · exact area4658
  · exact area4659
  · exact area4660
  · exact area4661
  · exact area4663
  · exact area4667
  · exact area4669
  · exact area4671
  · exact area4673
  · exact area4675
  · exact area4682
  · exact area4683
  · exact area4687
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0420
