import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0513
def c20608 : Cut := ⟨20608,[(73100456770960552,74279496396298625),(345532300200639129,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f20608 : AnnotatedLeaf := [⟨⟨19804502043563353,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7041376071838731,[0, 6, 2, 7, 10, 1, 5, 4]⟩,.terminal⟩,⟨⟨31049690049113125,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14162025873412725,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20608 : CornerProof.Search := .done
def c20610 : Cut := ⟨20610,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f20610 : AnnotatedLeaf := [⟨⟨19922380897612430,[4, 6, 2, 7, 10, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨12252504374956336,[6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨33135237179604542,[4, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6747471585754625,[6, 2, 7, 10, 1, 12, 4]⟩,.terminal⟩]
def t20610 : CornerProof.Search := .done
def c20624 : Cut := ⟨20624,[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-3229080932824647,-1076360310941549)]⟩
def f20624 : AnnotatedLeaf := [⟨⟨19009809463396512,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨35413318880928857,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8699076587121575,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8935389106480990,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t20624 : CornerProof.Search := .done
def c20627 : Cut := ⟨20627,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,0),(-4305441243766195,0)]⟩
def f20627 : AnnotatedLeaf := [⟨⟨9324108913607769,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25105960029437152,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12284275661284074,[6, 2, 7, 10, 1, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25343249433598939,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t20627 : CornerProof.Search := .done
def c20629 : Cut := ⟨20629,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,10611356628042660),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-16318180760227671,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f20629 : AnnotatedLeaf := [⟨⟨24804738822001907,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2962940172413230,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 4 7 true (.side 1 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨30898348060816018,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13391566982696779,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t20629 : CornerProof.Search := .done
def c20630 : Cut := ⟨20630,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,10611356628042660),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16065274457825232,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f20630 : AnnotatedLeaf := [⟨⟨20222234615950405,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨9119246075281396,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨30949921554366408,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11766191792329725,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t20630 : CornerProof.Search := .done
def c20631 : Cut := ⟨20631,[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f20631 : AnnotatedLeaf := [⟨⟨13008532578788654,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨216679851186348,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19450727411905668,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨39381654196047263,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20631 : CornerProof.Search := .done
def c20632 : Cut := ⟨20632,[(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(3537118876014220,14148475504056880),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f20632 : AnnotatedLeaf := [⟨⟨27984505843310004,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6216768925622,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨20182658711807330,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23884212713884979,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t20632 : CornerProof.Search := .done
def c20633 : Cut := ⟨20633,[(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(3537118876014220,10611356628042660),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f20633 : AnnotatedLeaf := [⟨⟨27984505843310004,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6216768925622,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨20182658711807330,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨23884212713884979,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t20633 : CornerProof.Search := .done
def c20647 : Cut := ⟨20647,[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f20647 : AnnotatedLeaf := [⟨⟨976602769925727,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19857543874564998,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17216354908120763,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨34007092485316446,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20647 : CornerProof.Search := .done
def c20656 : Cut := ⟨20656,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-14278408165199213,-13598483966856393),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f20656 : AnnotatedLeaf := [⟨⟨976602769925727,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19857543874564998,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17216354908120763,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨34007092485316446,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20656 : CornerProof.Search := .done
def c20660 : Cut := ⟨20660,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f20660 : AnnotatedLeaf := [⟨⟨16403082243711806,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14305285147081313,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18042258983713737,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23306967663421079,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t20660 : CornerProof.Search := .done
def c20672 : Cut := ⟨20672,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-16998104958570491,-16318180760227671),(-8610882487532389,-8072702332061615),(-16318180760227671,-14958332363542032),(-10763603109415486,-10225422953944712),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f20672 : AnnotatedLeaf := [⟨⟨12022444029076165,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2668836672670700,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨41099362050282901,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16266951285898168,[0, 9, 6, 2, 7, 1, 8, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t20672 : CornerProof.Search := .done
def c20673 : Cut := ⟨20673,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]⟩
def f20673 : AnnotatedLeaf := [⟨⟨23444072919327183,[0, 6, 2, 7, 1, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨17171058495656909,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨28097356566466852,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3345106056476990,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t20673 : CornerProof.Search := .done
def c20707 : Cut := ⟨20707,[(68384298269608258,68973818082277294),(340889831675870465,341331971535372243),(3537118876014220,7074237752028440),(-6119317785085377,-5779355685913967),(-6458161865649292,-5919981710178518),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-679924198342820),(-2152720621883098,-538180155470775)]⟩
def f20707 : AnnotatedLeaf := [⟨⟨2305338606055,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25083533400329540,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19263566838042133,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27708188460950207,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t20707 : CornerProof.Search := .done
def c20793 : Cut := ⟨20793,[(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-9518938776799475,-8839014578456656),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f20793 : AnnotatedLeaf := [⟨⟨14412380328179904,[9, 6, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7004831414504049,[8, 0, 2, 6, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24869042154230225,[8, 0, 6, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25771340141013755,[9, 6, 10, 1, 7, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t20793 : CornerProof.Search := .done
def c20803 : Cut := ⟨20803,[(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-9518938776799475,-8839014578456656),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20803 : AnnotatedLeaf := [⟨⟨8269952717923443,[9, 6, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨31937652177562809,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21239000990779578,[9, 6, 10, 1, 11, 7, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10610988151662103,[9, 6, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t20803 : CornerProof.Search := .done
def c20807 : Cut := ⟨20807,[(61310060517579817,63668139768255964),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f20807 : AnnotatedLeaf := [⟨⟨20902028191889632,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15402521277896875,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨24276556225358331,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11476488342783096,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t20807 : CornerProof.Search := .done
def cuts : List Cut := [c20608,c20610,c20624,c20627,c20629,c20630,c20631,c20632,c20633,c20647,c20656,c20660,c20672,c20673,c20707,c20793,c20803,c20807]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20608,t20608,c20608.box),(f20610,t20610,c20610.box),(f20624,t20624,c20624.box),(f20627,t20627,c20627.box),(f20629,t20629,c20629.box),(f20630,t20630,c20630.box),(f20631,t20631,c20631.box),(f20632,t20632,c20632.box),(f20633,t20633,c20633.box),(f20647,t20647,c20647.box),(f20656,t20656,c20656.box),(f20660,t20660,c20660.box),(f20672,t20672,c20672.box),(f20673,t20673,c20673.box),(f20707,t20707,c20707.box),(f20793,t20793,c20793.box),(f20803,t20803,c20803.box),(f20807,t20807,c20807.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20608 : FifthStrict.CornerKernel.rawCheck f20608 t20608 c20608.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20608 : StrictCut c20608 := physical c20608 f20608 t20608 check20608
theorem check20610 : FifthStrict.CornerKernel.rawCheck f20610 t20610 c20610.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20610 : StrictCut c20610 := physical c20610 f20610 t20610 check20610
theorem check20624 : FifthStrict.CornerKernel.rawCheck f20624 t20624 c20624.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20624 : StrictCut c20624 := physical c20624 f20624 t20624 check20624
theorem check20627 : FifthStrict.CornerKernel.rawCheck f20627 t20627 c20627.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20627 : StrictCut c20627 := physical c20627 f20627 t20627 check20627
theorem check20629 : FifthStrict.CornerKernel.rawCheck f20629 t20629 c20629.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20629 : StrictCut c20629 := physical c20629 f20629 t20629 check20629
theorem check20630 : FifthStrict.CornerKernel.rawCheck f20630 t20630 c20630.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20630 : StrictCut c20630 := physical c20630 f20630 t20630 check20630
theorem check20631 : FifthStrict.CornerKernel.rawCheck f20631 t20631 c20631.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20631 : StrictCut c20631 := physical c20631 f20631 t20631 check20631
theorem check20632 : FifthStrict.CornerKernel.rawCheck f20632 t20632 c20632.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20632 : StrictCut c20632 := physical c20632 f20632 t20632 check20632
theorem check20633 : FifthStrict.CornerKernel.rawCheck f20633 t20633 c20633.box = true := check_of_batch batchCheckOK 8 rfl
theorem area20633 : StrictCut c20633 := physical c20633 f20633 t20633 check20633
theorem check20647 : FifthStrict.CornerKernel.rawCheck f20647 t20647 c20647.box = true := check_of_batch batchCheckOK 9 rfl
theorem area20647 : StrictCut c20647 := physical c20647 f20647 t20647 check20647
theorem check20656 : FifthStrict.CornerKernel.rawCheck f20656 t20656 c20656.box = true := check_of_batch batchCheckOK 10 rfl
theorem area20656 : StrictCut c20656 := physical c20656 f20656 t20656 check20656
theorem check20660 : FifthStrict.CornerKernel.rawCheck f20660 t20660 c20660.box = true := check_of_batch batchCheckOK 11 rfl
theorem area20660 : StrictCut c20660 := physical c20660 f20660 t20660 check20660
theorem check20672 : FifthStrict.CornerKernel.rawCheck f20672 t20672 c20672.box = true := check_of_batch batchCheckOK 12 rfl
theorem area20672 : StrictCut c20672 := physical c20672 f20672 t20672 check20672
theorem check20673 : FifthStrict.CornerKernel.rawCheck f20673 t20673 c20673.box = true := check_of_batch batchCheckOK 13 rfl
theorem area20673 : StrictCut c20673 := physical c20673 f20673 t20673 check20673
theorem check20707 : FifthStrict.CornerKernel.rawCheck f20707 t20707 c20707.box = true := check_of_batch batchCheckOK 14 rfl
theorem area20707 : StrictCut c20707 := physical c20707 f20707 t20707 check20707
theorem check20793 : FifthStrict.CornerKernel.rawCheck f20793 t20793 c20793.box = true := check_of_batch batchCheckOK 15 rfl
theorem area20793 : StrictCut c20793 := physical c20793 f20793 t20793 check20793
theorem check20803 : FifthStrict.CornerKernel.rawCheck f20803 t20803 c20803.box = true := check_of_batch batchCheckOK 16 rfl
theorem area20803 : StrictCut c20803 := physical c20803 f20803 t20803 check20803
theorem check20807 : FifthStrict.CornerKernel.rawCheck f20807 t20807 c20807.box = true := check_of_batch batchCheckOK 17 rfl
theorem area20807 : StrictCut c20807 := physical c20807 f20807 t20807 check20807
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20608
  · exact area20610
  · exact area20624
  · exact area20627
  · exact area20629
  · exact area20630
  · exact area20631
  · exact area20632
  · exact area20633
  · exact area20647
  · exact area20656
  · exact area20660
  · exact area20672
  · exact area20673
  · exact area20707
  · exact area20793
  · exact area20803
  · exact area20807
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0513
