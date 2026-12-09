import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0413
def c3824 : Cut := ⟨3824,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3824 : AnnotatedLeaf := [⟨⟨23397689999061648,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10113649808146462,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8631420126812296,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨29914834103907527,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t3824 : CornerProof.Search := .done
def c3832 : Cut := ⟨3832,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3832 : AnnotatedLeaf := [⟨⟨23397689999061648,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10113649808146462,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8631420126812296,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨29914834103907527,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t3832 : CornerProof.Search := .done
def c3841 : Cut := ⟨3841,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3841 : AnnotatedLeaf := [⟨⟨23397689999061648,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10113649808146462,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8631420126812296,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨29914834103907527,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t3841 : CornerProof.Search := .done
def c3852 : Cut := ⟨3852,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3852 : AnnotatedLeaf := [⟨⟨9340005818318846,[2, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14766173516479950,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5709058318081337,[2, 7, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨42242356385047800,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t3852 : CornerProof.Search := .done
def c3856 : Cut := ⟨3856,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f3856 : AnnotatedLeaf := [⟨⟨2243286350821568,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1361460864134762,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨32419732725466751,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨36033114097504854,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t3856 : CornerProof.Search := .done
def c3860 : Cut := ⟨3860,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f3860 : AnnotatedLeaf := [⟨⟨9340005818318846,[2, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14766173516479950,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5709058318081337,[2, 7, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨42242356385047800,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t3860 : CornerProof.Search := .done
def c3864 : Cut := ⟨3864,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f3864 : AnnotatedLeaf := [⟨⟨2212088227304687,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6162107554156642,[2, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨39606505457602353,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨24076892798864252,[2, 7, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t3864 : CornerProof.Search := .done
def c3867 : Cut := ⟨3867,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3867 : AnnotatedLeaf := [⟨⟨9340005818318846,[2, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14766173516479950,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5709058318081337,[2, 7, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨42242356385047800,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t3867 : CornerProof.Search := .done
def c3868 : Cut := ⟨3868,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f3868 : AnnotatedLeaf := [⟨⟨9340005818318846,[2, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14766173516479950,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5709058318081337,[2, 7, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨42242356385047800,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t3868 : CornerProof.Search := .done
def c3869 : Cut := ⟨3869,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f3869 : AnnotatedLeaf := [⟨⟨6949019932566933,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47506579203354594,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13149542831295491,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4452452070710916,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t3869 : CornerProof.Search := .done
def c3880 : Cut := ⟨3880,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3880 : AnnotatedLeaf := [⟨⟨9340005818318846,[2, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14766173516479950,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5709058318081337,[2, 7, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨42242356385047800,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t3880 : CornerProof.Search := .done
def c3892 : Cut := ⟨3892,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f3892 : AnnotatedLeaf := [⟨⟨5823578022666572,[9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20811156597032340,[9, 6, 2, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3081264437454701,[9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42341594980774321,[9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t3892 : CornerProof.Search := .done
def c3896 : Cut := ⟨3896,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f3896 : AnnotatedLeaf := [⟨⟨3888026081192853,[0, 6, 2, 10, 1, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨8506110881410318,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨7225865771146518,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨52437591304178245,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t3896 : CornerProof.Search := .done
def c3898 : Cut := ⟨3898,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f3898 : AnnotatedLeaf := [⟨⟨5823578022666572,[9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨20811156597032340,[9, 6, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨3081264437454701,[9, 6, 2, 7, 1, 3, 12]⟩,.terminal⟩,⟨⟨42341594980774321,[9, 6, 2, 7, 1, 8, 4, 12]⟩,.terminal⟩]
def t3898 : CornerProof.Search := .done
def c3901 : Cut := ⟨3901,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f3901 : AnnotatedLeaf := [⟨⟨2158662923433028,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27853697098779568,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13087598435373649,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28957635580341688,[0, 6, 2, 7, 10, 1, 3, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t3901 : CornerProof.Search := .done
def c3902 : Cut := ⟨3902,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f3902 : AnnotatedLeaf := [⟨⟨3888026081192853,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨8506110881410318,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨7225865771146518,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨52437591304178245,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t3902 : CornerProof.Search := .done
def c3903 : Cut := ⟨3903,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f3903 : AnnotatedLeaf := [⟨⟨5823578022666572,[9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20811156597032340,[9, 6, 2, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3081264437454701,[9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42341594980774321,[9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t3903 : CornerProof.Search := .done
def c3907 : Cut := ⟨3907,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f3907 : AnnotatedLeaf := [⟨⟨3888026081192853,[0, 6, 2, 10, 1, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨8506110881410318,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨7225865771146518,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨52437591304178245,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t3907 : CornerProof.Search := .done
def cuts : List Cut := [c3824,c3832,c3841,c3852,c3856,c3860,c3864,c3867,c3868,c3869,c3880,c3892,c3896,c3898,c3901,c3902,c3903,c3907]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3824,t3824,c3824.box),(f3832,t3832,c3832.box),(f3841,t3841,c3841.box),(f3852,t3852,c3852.box),(f3856,t3856,c3856.box),(f3860,t3860,c3860.box),(f3864,t3864,c3864.box),(f3867,t3867,c3867.box),(f3868,t3868,c3868.box),(f3869,t3869,c3869.box),(f3880,t3880,c3880.box),(f3892,t3892,c3892.box),(f3896,t3896,c3896.box),(f3898,t3898,c3898.box),(f3901,t3901,c3901.box),(f3902,t3902,c3902.box),(f3903,t3903,c3903.box),(f3907,t3907,c3907.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3824 : FifthStrict.CornerKernel.rawCheck f3824 t3824 c3824.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3824 : StrictCut c3824 := physical c3824 f3824 t3824 check3824
theorem check3832 : FifthStrict.CornerKernel.rawCheck f3832 t3832 c3832.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3832 : StrictCut c3832 := physical c3832 f3832 t3832 check3832
theorem check3841 : FifthStrict.CornerKernel.rawCheck f3841 t3841 c3841.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3841 : StrictCut c3841 := physical c3841 f3841 t3841 check3841
theorem check3852 : FifthStrict.CornerKernel.rawCheck f3852 t3852 c3852.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3852 : StrictCut c3852 := physical c3852 f3852 t3852 check3852
theorem check3856 : FifthStrict.CornerKernel.rawCheck f3856 t3856 c3856.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3856 : StrictCut c3856 := physical c3856 f3856 t3856 check3856
theorem check3860 : FifthStrict.CornerKernel.rawCheck f3860 t3860 c3860.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3860 : StrictCut c3860 := physical c3860 f3860 t3860 check3860
theorem check3864 : FifthStrict.CornerKernel.rawCheck f3864 t3864 c3864.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3864 : StrictCut c3864 := physical c3864 f3864 t3864 check3864
theorem check3867 : FifthStrict.CornerKernel.rawCheck f3867 t3867 c3867.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3867 : StrictCut c3867 := physical c3867 f3867 t3867 check3867
theorem check3868 : FifthStrict.CornerKernel.rawCheck f3868 t3868 c3868.box = true := check_of_batch batchCheckOK 8 rfl
theorem area3868 : StrictCut c3868 := physical c3868 f3868 t3868 check3868
theorem check3869 : FifthStrict.CornerKernel.rawCheck f3869 t3869 c3869.box = true := check_of_batch batchCheckOK 9 rfl
theorem area3869 : StrictCut c3869 := physical c3869 f3869 t3869 check3869
theorem check3880 : FifthStrict.CornerKernel.rawCheck f3880 t3880 c3880.box = true := check_of_batch batchCheckOK 10 rfl
theorem area3880 : StrictCut c3880 := physical c3880 f3880 t3880 check3880
theorem check3892 : FifthStrict.CornerKernel.rawCheck f3892 t3892 c3892.box = true := check_of_batch batchCheckOK 11 rfl
theorem area3892 : StrictCut c3892 := physical c3892 f3892 t3892 check3892
theorem check3896 : FifthStrict.CornerKernel.rawCheck f3896 t3896 c3896.box = true := check_of_batch batchCheckOK 12 rfl
theorem area3896 : StrictCut c3896 := physical c3896 f3896 t3896 check3896
theorem check3898 : FifthStrict.CornerKernel.rawCheck f3898 t3898 c3898.box = true := check_of_batch batchCheckOK 13 rfl
theorem area3898 : StrictCut c3898 := physical c3898 f3898 t3898 check3898
theorem check3901 : FifthStrict.CornerKernel.rawCheck f3901 t3901 c3901.box = true := check_of_batch batchCheckOK 14 rfl
theorem area3901 : StrictCut c3901 := physical c3901 f3901 t3901 check3901
theorem check3902 : FifthStrict.CornerKernel.rawCheck f3902 t3902 c3902.box = true := check_of_batch batchCheckOK 15 rfl
theorem area3902 : StrictCut c3902 := physical c3902 f3902 t3902 check3902
theorem check3903 : FifthStrict.CornerKernel.rawCheck f3903 t3903 c3903.box = true := check_of_batch batchCheckOK 16 rfl
theorem area3903 : StrictCut c3903 := physical c3903 f3903 t3903 check3903
theorem check3907 : FifthStrict.CornerKernel.rawCheck f3907 t3907 c3907.box = true := check_of_batch batchCheckOK 17 rfl
theorem area3907 : StrictCut c3907 := physical c3907 f3907 t3907 check3907
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3824
  · exact area3832
  · exact area3841
  · exact area3852
  · exact area3856
  · exact area3860
  · exact area3864
  · exact area3867
  · exact area3868
  · exact area3869
  · exact area3880
  · exact area3892
  · exact area3896
  · exact area3898
  · exact area3901
  · exact area3902
  · exact area3903
  · exact area3907
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0413
