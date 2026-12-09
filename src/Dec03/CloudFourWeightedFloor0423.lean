import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0423
def c4885 : Cut := ⟨4885,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f4885 : AnnotatedLeaf := [⟨⟨12616368791963365,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨28788007320232793,[2, 7, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26731478470301154,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3921739455430622,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4885 : CornerProof.Search := .done
def c4923 : Cut := ⟨4923,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-6458161865649292,-4305441243766195),(-8499052479285246,-8159090380113836),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f4923 : AnnotatedLeaf := [⟨⟨2443087865986003,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7727033334492795,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46039071561551738,[2, 1, 4, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨15848401275897398,[0, 9, 6, 2, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t4923 : CornerProof.Search := .done
def c4928 : Cut := ⟨4928,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4928 : AnnotatedLeaf := [⟨⟨26999917507674408,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5230699302025999,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1981154733070522,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37845822495157005,[9, 6, 2, 7, 10, 1, 3, 5, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4928 : CornerProof.Search := .done
def c4929 : Cut := ⟨4929,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f4929 : AnnotatedLeaf := [⟨⟨48657964632122385,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6354552046267453,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6550764658463736,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10494312701074360,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t4929 : CornerProof.Search := .done
def c4935 : Cut := ⟨4935,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f4935 : AnnotatedLeaf := [⟨⟨868376226740205,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20703469549053919,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27723334274364373,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22762413987769437,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t4935 : CornerProof.Search := .done
def c4938 : Cut := ⟨4938,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f4938 : AnnotatedLeaf := [⟨⟨6640861229201478,[4, 0, 9, 6, 2, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨45619325699987266,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10699662515115553,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9097744593623637,[2, 7, 1, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4938 : CornerProof.Search := .done
def c4942 : Cut := ⟨4942,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f4942 : AnnotatedLeaf := [⟨⟨868376226740205,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20703469549053919,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27723334274364373,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22762413987769437,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t4942 : CornerProof.Search := .done
def c4971 : Cut := ⟨4971,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4971 : AnnotatedLeaf := [⟨⟨13065680460822351,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6580662153414372,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6111171043575440,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨46300080380115772,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4971 : CornerProof.Search := .done
def c4972 : Cut := ⟨4972,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4972 : AnnotatedLeaf := [⟨⟨13065680460822351,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6580662153414372,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6111171043575440,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨46300080380115772,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4972 : CornerProof.Search := .done
def c4974 : Cut := ⟨4974,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4974 : AnnotatedLeaf := [⟨⟨13065680460822351,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6580662153414372,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6111171043575440,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨46300080380115772,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4974 : CornerProof.Search := .done
def c4975 : Cut := ⟨4975,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4975 : AnnotatedLeaf := [⟨⟨13065680460822351,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6580662153414372,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6111171043575440,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨46300080380115772,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4975 : CornerProof.Search := .done
def c4977 : Cut := ⟨4977,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4977 : AnnotatedLeaf := [⟨⟨13065680460822351,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6580662153414372,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6111171043575440,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨46300080380115772,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t4977 : CornerProof.Search := .done
def c4979 : Cut := ⟨4979,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4979 : AnnotatedLeaf := [⟨⟨13065680460822351,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6580662153414372,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6111171043575440,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨46300080380115772,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t4979 : CornerProof.Search := .done
def c4981 : Cut := ⟨4981,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4981 : AnnotatedLeaf := [⟨⟨13065680460822351,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6580662153414372,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6111171043575440,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨46300080380115772,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t4981 : CornerProof.Search := .done
def c4983 : Cut := ⟨4983,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4983 : AnnotatedLeaf := [⟨⟨13065680460822351,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6580662153414372,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6111171043575440,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨46300080380115772,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t4983 : CornerProof.Search := .done
def c4985 : Cut := ⟨4985,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4985 : AnnotatedLeaf := [⟨⟨13065680460822351,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6580662153414372,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6111171043575440,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨46300080380115772,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t4985 : CornerProof.Search := .done
def c4987 : Cut := ⟨4987,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4987 : AnnotatedLeaf := [⟨⟨13065680460822351,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6580662153414372,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6111171043575440,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨46300080380115772,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t4987 : CornerProof.Search := .done
def c4988 : Cut := ⟨4988,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4988 : AnnotatedLeaf := [⟨⟨13065680460822351,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6580662153414372,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6111171043575440,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨46300080380115772,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t4988 : CornerProof.Search := .done
def cuts : List Cut := [c4885,c4923,c4928,c4929,c4935,c4938,c4942,c4971,c4972,c4974,c4975,c4977,c4979,c4981,c4983,c4985,c4987,c4988]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4885,t4885,c4885.box),(f4923,t4923,c4923.box),(f4928,t4928,c4928.box),(f4929,t4929,c4929.box),(f4935,t4935,c4935.box),(f4938,t4938,c4938.box),(f4942,t4942,c4942.box),(f4971,t4971,c4971.box),(f4972,t4972,c4972.box),(f4974,t4974,c4974.box),(f4975,t4975,c4975.box),(f4977,t4977,c4977.box),(f4979,t4979,c4979.box),(f4981,t4981,c4981.box),(f4983,t4983,c4983.box),(f4985,t4985,c4985.box),(f4987,t4987,c4987.box),(f4988,t4988,c4988.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4885 : FifthStrict.CornerKernel.rawCheck f4885 t4885 c4885.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4885 : StrictCut c4885 := physical c4885 f4885 t4885 check4885
theorem check4923 : FifthStrict.CornerKernel.rawCheck f4923 t4923 c4923.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4923 : StrictCut c4923 := physical c4923 f4923 t4923 check4923
theorem check4928 : FifthStrict.CornerKernel.rawCheck f4928 t4928 c4928.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4928 : StrictCut c4928 := physical c4928 f4928 t4928 check4928
theorem check4929 : FifthStrict.CornerKernel.rawCheck f4929 t4929 c4929.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4929 : StrictCut c4929 := physical c4929 f4929 t4929 check4929
theorem check4935 : FifthStrict.CornerKernel.rawCheck f4935 t4935 c4935.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4935 : StrictCut c4935 := physical c4935 f4935 t4935 check4935
theorem check4938 : FifthStrict.CornerKernel.rawCheck f4938 t4938 c4938.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4938 : StrictCut c4938 := physical c4938 f4938 t4938 check4938
theorem check4942 : FifthStrict.CornerKernel.rawCheck f4942 t4942 c4942.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4942 : StrictCut c4942 := physical c4942 f4942 t4942 check4942
theorem check4971 : FifthStrict.CornerKernel.rawCheck f4971 t4971 c4971.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4971 : StrictCut c4971 := physical c4971 f4971 t4971 check4971
theorem check4972 : FifthStrict.CornerKernel.rawCheck f4972 t4972 c4972.box = true := check_of_batch batchCheckOK 8 rfl
theorem area4972 : StrictCut c4972 := physical c4972 f4972 t4972 check4972
theorem check4974 : FifthStrict.CornerKernel.rawCheck f4974 t4974 c4974.box = true := check_of_batch batchCheckOK 9 rfl
theorem area4974 : StrictCut c4974 := physical c4974 f4974 t4974 check4974
theorem check4975 : FifthStrict.CornerKernel.rawCheck f4975 t4975 c4975.box = true := check_of_batch batchCheckOK 10 rfl
theorem area4975 : StrictCut c4975 := physical c4975 f4975 t4975 check4975
theorem check4977 : FifthStrict.CornerKernel.rawCheck f4977 t4977 c4977.box = true := check_of_batch batchCheckOK 11 rfl
theorem area4977 : StrictCut c4977 := physical c4977 f4977 t4977 check4977
theorem check4979 : FifthStrict.CornerKernel.rawCheck f4979 t4979 c4979.box = true := check_of_batch batchCheckOK 12 rfl
theorem area4979 : StrictCut c4979 := physical c4979 f4979 t4979 check4979
theorem check4981 : FifthStrict.CornerKernel.rawCheck f4981 t4981 c4981.box = true := check_of_batch batchCheckOK 13 rfl
theorem area4981 : StrictCut c4981 := physical c4981 f4981 t4981 check4981
theorem check4983 : FifthStrict.CornerKernel.rawCheck f4983 t4983 c4983.box = true := check_of_batch batchCheckOK 14 rfl
theorem area4983 : StrictCut c4983 := physical c4983 f4983 t4983 check4983
theorem check4985 : FifthStrict.CornerKernel.rawCheck f4985 t4985 c4985.box = true := check_of_batch batchCheckOK 15 rfl
theorem area4985 : StrictCut c4985 := physical c4985 f4985 t4985 check4985
theorem check4987 : FifthStrict.CornerKernel.rawCheck f4987 t4987 c4987.box = true := check_of_batch batchCheckOK 16 rfl
theorem area4987 : StrictCut c4987 := physical c4987 f4987 t4987 check4987
theorem check4988 : FifthStrict.CornerKernel.rawCheck f4988 t4988 c4988.box = true := check_of_batch batchCheckOK 17 rfl
theorem area4988 : StrictCut c4988 := physical c4988 f4988 t4988 check4988
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4885
  · exact area4923
  · exact area4928
  · exact area4929
  · exact area4935
  · exact area4938
  · exact area4942
  · exact area4971
  · exact area4972
  · exact area4974
  · exact area4975
  · exact area4977
  · exact area4979
  · exact area4981
  · exact area4983
  · exact area4985
  · exact area4987
  · exact area4988
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0423
