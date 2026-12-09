import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0412
def c3767 : Cut := ⟨3767,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f3767 : AnnotatedLeaf := [⟨⟨7793665712275607,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16705295340332065,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6291998422892116,[0, 9, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨41266634562428146,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t3767 : CornerProof.Search := .done
def c3768 : Cut := ⟨3768,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3768 : AnnotatedLeaf := [⟨⟨7793665712275607,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16705295340332065,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6291998422892116,[0, 9, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨41266634562428146,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t3768 : CornerProof.Search := .done
def c3771 : Cut := ⟨3771,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f3771 : AnnotatedLeaf := [⟨⟨10300316240781129,[6, 2, 10, 1, 11, 5, 0]⟩,.terminal⟩,⟨⟨22066207060306450,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨11000292284819228,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨28690778452021127,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t3771 : CornerProof.Search := .done
def c3774 : Cut := ⟨3774,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f3774 : AnnotatedLeaf := [⟨⟨10300316240781129,[6, 2, 10, 1, 11, 5, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨22066207060306450,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨11000292284819228,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨28690778452021127,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t3774 : CornerProof.Search := .done
def c3778 : Cut := ⟨3778,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3778 : AnnotatedLeaf := [⟨⟨25535015227748166,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7846704713173540,[6, 2, 1, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37844800286127983,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨831073810878244,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t3778 : CornerProof.Search := .done
def c3781 : Cut := ⟨3781,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-494305007037020)]⟩
def f3781 : AnnotatedLeaf := [⟨⟨19926200670668561,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩,⟨⟨6229888085250859,[6, 2, 7, 10, 1, 12, 0]⟩,.terminal⟩,⟨⟨1699547456917665,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨44201957825090849,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t3781 : CornerProof.Search := .done
def c3783 : Cut := ⟨3783,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f3783 : AnnotatedLeaf := [⟨⟨1569978032646635,[9, 6, 2, 7, 1, 11, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨26679872118487882,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨39496939036015010,[9, 6, 2, 1, 5, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨4310804850778407,[9, 6, 2, 7, 1, 12, 0]⟩,(.rotate 1 .terminal)⟩]
def t3783 : CornerProof.Search := .done
def c3784 : Cut := ⟨3784,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3784 : AnnotatedLeaf := [⟨⟨4665973056854058,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3852182908424157,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13489363693440243,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨50050074379209477,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t3784 : CornerProof.Search := .done
def c3786 : Cut := ⟨3786,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3786 : AnnotatedLeaf := [⟨⟨3914226518417672,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7035437380203938,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20597716815131787,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40510213324174536,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩]
def t3786 : CornerProof.Search := .done
def c3793 : Cut := ⟨3793,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3793 : AnnotatedLeaf := [⟨⟨3914226518417672,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨7035437380203938,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨20597716815131787,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨40510213324174536,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.rotate 2 .terminal)⟩]
def t3793 : CornerProof.Search := .done
def c3805 : Cut := ⟨3805,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3805 : AnnotatedLeaf := [⟨⟨23397689999061648,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10113649808146462,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8631420126812296,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨29914834103907527,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t3805 : CornerProof.Search := .done
def c3807 : Cut := ⟨3807,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3807 : AnnotatedLeaf := [⟨⟨23397689999061648,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10113649808146462,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8631420126812296,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨29914834103907527,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t3807 : CornerProof.Search := .done
def c3812 : Cut := ⟨3812,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3812 : AnnotatedLeaf := [⟨⟨23397689999061648,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10113649808146462,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8631420126812296,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨29914834103907527,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t3812 : CornerProof.Search := .done
def c3814 : Cut := ⟨3814,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3814 : AnnotatedLeaf := [⟨⟨23397689999061648,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10113649808146462,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8631420126812296,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨29914834103907527,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t3814 : CornerProof.Search := .done
def c3816 : Cut := ⟨3816,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3816 : AnnotatedLeaf := [⟨⟨23397689999061648,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10113649808146462,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8631420126812296,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨29914834103907527,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t3816 : CornerProof.Search := .done
def c3818 : Cut := ⟨3818,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3818 : AnnotatedLeaf := [⟨⟨23397689999061648,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10113649808146462,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8631420126812296,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29914834103907527,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t3818 : CornerProof.Search := .done
def c3820 : Cut := ⟨3820,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3820 : AnnotatedLeaf := [⟨⟨23397689999061648,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10113649808146462,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8631420126812296,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨29914834103907527,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t3820 : CornerProof.Search := .done
def c3822 : Cut := ⟨3822,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3822 : AnnotatedLeaf := [⟨⟨23397689999061648,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10113649808146462,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8631420126812296,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨29914834103907527,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t3822 : CornerProof.Search := .done
def cuts : List Cut := [c3767,c3768,c3771,c3774,c3778,c3781,c3783,c3784,c3786,c3793,c3805,c3807,c3812,c3814,c3816,c3818,c3820,c3822]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3767,t3767,c3767.box),(f3768,t3768,c3768.box),(f3771,t3771,c3771.box),(f3774,t3774,c3774.box),(f3778,t3778,c3778.box),(f3781,t3781,c3781.box),(f3783,t3783,c3783.box),(f3784,t3784,c3784.box),(f3786,t3786,c3786.box),(f3793,t3793,c3793.box),(f3805,t3805,c3805.box),(f3807,t3807,c3807.box),(f3812,t3812,c3812.box),(f3814,t3814,c3814.box),(f3816,t3816,c3816.box),(f3818,t3818,c3818.box),(f3820,t3820,c3820.box),(f3822,t3822,c3822.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3767 : FifthStrict.CornerKernel.rawCheck f3767 t3767 c3767.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3767 : StrictCut c3767 := physical c3767 f3767 t3767 check3767
theorem check3768 : FifthStrict.CornerKernel.rawCheck f3768 t3768 c3768.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3768 : StrictCut c3768 := physical c3768 f3768 t3768 check3768
theorem check3771 : FifthStrict.CornerKernel.rawCheck f3771 t3771 c3771.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3771 : StrictCut c3771 := physical c3771 f3771 t3771 check3771
theorem check3774 : FifthStrict.CornerKernel.rawCheck f3774 t3774 c3774.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3774 : StrictCut c3774 := physical c3774 f3774 t3774 check3774
theorem check3778 : FifthStrict.CornerKernel.rawCheck f3778 t3778 c3778.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3778 : StrictCut c3778 := physical c3778 f3778 t3778 check3778
theorem check3781 : FifthStrict.CornerKernel.rawCheck f3781 t3781 c3781.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3781 : StrictCut c3781 := physical c3781 f3781 t3781 check3781
theorem check3783 : FifthStrict.CornerKernel.rawCheck f3783 t3783 c3783.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3783 : StrictCut c3783 := physical c3783 f3783 t3783 check3783
theorem check3784 : FifthStrict.CornerKernel.rawCheck f3784 t3784 c3784.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3784 : StrictCut c3784 := physical c3784 f3784 t3784 check3784
theorem check3786 : FifthStrict.CornerKernel.rawCheck f3786 t3786 c3786.box = true := check_of_batch batchCheckOK 8 rfl
theorem area3786 : StrictCut c3786 := physical c3786 f3786 t3786 check3786
theorem check3793 : FifthStrict.CornerKernel.rawCheck f3793 t3793 c3793.box = true := check_of_batch batchCheckOK 9 rfl
theorem area3793 : StrictCut c3793 := physical c3793 f3793 t3793 check3793
theorem check3805 : FifthStrict.CornerKernel.rawCheck f3805 t3805 c3805.box = true := check_of_batch batchCheckOK 10 rfl
theorem area3805 : StrictCut c3805 := physical c3805 f3805 t3805 check3805
theorem check3807 : FifthStrict.CornerKernel.rawCheck f3807 t3807 c3807.box = true := check_of_batch batchCheckOK 11 rfl
theorem area3807 : StrictCut c3807 := physical c3807 f3807 t3807 check3807
theorem check3812 : FifthStrict.CornerKernel.rawCheck f3812 t3812 c3812.box = true := check_of_batch batchCheckOK 12 rfl
theorem area3812 : StrictCut c3812 := physical c3812 f3812 t3812 check3812
theorem check3814 : FifthStrict.CornerKernel.rawCheck f3814 t3814 c3814.box = true := check_of_batch batchCheckOK 13 rfl
theorem area3814 : StrictCut c3814 := physical c3814 f3814 t3814 check3814
theorem check3816 : FifthStrict.CornerKernel.rawCheck f3816 t3816 c3816.box = true := check_of_batch batchCheckOK 14 rfl
theorem area3816 : StrictCut c3816 := physical c3816 f3816 t3816 check3816
theorem check3818 : FifthStrict.CornerKernel.rawCheck f3818 t3818 c3818.box = true := check_of_batch batchCheckOK 15 rfl
theorem area3818 : StrictCut c3818 := physical c3818 f3818 t3818 check3818
theorem check3820 : FifthStrict.CornerKernel.rawCheck f3820 t3820 c3820.box = true := check_of_batch batchCheckOK 16 rfl
theorem area3820 : StrictCut c3820 := physical c3820 f3820 t3820 check3820
theorem check3822 : FifthStrict.CornerKernel.rawCheck f3822 t3822 c3822.box = true := check_of_batch batchCheckOK 17 rfl
theorem area3822 : StrictCut c3822 := physical c3822 f3822 t3822 check3822
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3767
  · exact area3768
  · exact area3771
  · exact area3774
  · exact area3778
  · exact area3781
  · exact area3783
  · exact area3784
  · exact area3786
  · exact area3793
  · exact area3805
  · exact area3807
  · exact area3812
  · exact area3814
  · exact area3816
  · exact area3818
  · exact area3820
  · exact area3822
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0412
