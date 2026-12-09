import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0519
def c21707 : Cut := ⟨21707,[(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f21707 : AnnotatedLeaf := [⟨⟨8304549514376092,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2983452519477631,[0, 9, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨45143844082067992,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15625747922006219,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t21707 : CornerProof.Search := .done
def c21716 : Cut := ⟨21716,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f21716 : AnnotatedLeaf := [⟨⟨17356906758897495,[2, 7, 10, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20540948452856704,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16919336442641425,[0, 9, 2, 7, 3, 4, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17240402383532310,[0, 2, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t21716 : CornerProof.Search := .done
def c21723 : Cut := ⟨21723,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f21723 : AnnotatedLeaf := [⟨⟨27003688497743195,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20079609939207224,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8727001066539094,[0, 9, 2, 7, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨16247294534438422,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21723 : CornerProof.Search := .done
def c21730 : Cut := ⟨21730,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(6799241983428195,8159090380113834),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21730 : AnnotatedLeaf := [⟨⟨31958504604512565,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21440176908809229,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨195815286623155,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18463097237982985,[0, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t21730 : CornerProof.Search := .done
def c21738 : Cut := ⟨21738,[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]⟩
def f21738 : AnnotatedLeaf := [⟨⟨34416956334427464,[7, 10, 1, 11, 5, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨17805466434705101,[0, 2, 10, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨11465377205897636,[0, 9, 7, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨8369794062897734,[0, 9, 7, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t21738 : CornerProof.Search := .done
def c21743 : Cut := ⟨21743,[(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f21743 : AnnotatedLeaf := [⟨⟨27003688497743195,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20079609939207224,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8727001066539094,[0, 9, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16247294534438422,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21743 : CornerProof.Search := .done
def c21744 : Cut := ⟨21744,[(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f21744 : AnnotatedLeaf := [⟨⟨27003688497743195,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20079609939207224,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8727001066539094,[0, 9, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16247294534438422,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21744 : CornerProof.Search := .done
def c21745 : Cut := ⟨21745,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21745 : AnnotatedLeaf := [⟨⟨15332936988716705,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19702730852105539,[0, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17210104903427935,[0, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19811821293677755,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t21745 : CornerProof.Search := .done
def c21756 : Cut := ⟨21756,[(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,12663307901353207),(13598483966856391,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]⟩
def f21756 : AnnotatedLeaf := [⟨⟨8739901690454794,[0, 2, 3, 1, 5, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨2767324199666693,[0, 7, 3, 1, 5, 6, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨2712152726275630,[0, 2, 10, 1, 5, 4, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨57838215421530818,[0, 7, 1, 5, 4, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t21756 : CornerProof.Search := .done
def c21758 : Cut := ⟨21758,[(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(8610882487532388,11119234717878395),(13598483966856391,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]⟩
def f21758 : AnnotatedLeaf := [⟨⟨8739901690454794,[0, 2, 3, 1, 5, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨2767324199666693,[0, 7, 3, 1, 5, 6, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨2712152726275630,[0, 2, 10, 1, 5, 4, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨57838215421530818,[0, 7, 1, 5, 4, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t21758 : CornerProof.Search := .done
def c21761 : Cut := ⟨21761,[(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(565629775343582,4305441243766194)]⟩
def f21761 : AnnotatedLeaf := [⟨⟨19736363734122742,[0, 9, 1, 3, 5, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10810439248503445,[0, 9, 2, 1, 3, 5, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11977484257714508,[0, 10, 1, 3, 5, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29533306797587238,[0, 7, 1, 3, 11, 5, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t21761 : CornerProof.Search := .done
def c21769 : Cut := ⟨21769,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-2009862838823203),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f21769 : AnnotatedLeaf := [⟨⟨4712261707054780,[11, 0, 2, 1, 8, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21348436897806049,[11, 0, 2, 7, 1, 8, 5, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨28200127629202307,[2, 1, 4, 11, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨17796767803864798,[2, 7, 12, 1, 4, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t21769 : CornerProof.Search := .done
def c21803 : Cut := ⟨21803,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-5408429718008518),(-16318180760227671,-13598483966856393),(-12762831688510572,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]⟩
def f21803 : AnnotatedLeaf := [⟨⟨16841373961786245,[9, 2, 7, 10, 1, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9327084397165461,[9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20021401474476817,[4, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨25867734204499411,[4, 0, 9, 6, 2, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t21803 : CornerProof.Search := .done
def c21842 : Cut := ⟨21842,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]⟩
def f21842 : AnnotatedLeaf := [⟨⟨15722097572146213,[4, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8464147213279719,[4, 9, 6, 2, 10, 1, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27525648344680843,[2, 7, 1, 11, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20345700907821158,[6, 2, 7, 10, 1, 4]⟩,.terminal⟩]
def t21842 : CornerProof.Search := .done
def c21844 : Cut := ⟨21844,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(-10225422953944712,-9687242798473938),(-18017991256084720,-17678029156913310),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f21844 : AnnotatedLeaf := [⟨⟨15722097572146213,[4, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8464147213279719,[4, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27525648344680843,[2, 7, 1, 11, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20345700907821158,[6, 2, 7, 10, 1, 4]⟩,.terminal⟩]
def t21844 : CornerProof.Search := .done
def c24585 : Cut := ⟨24585,[(71067360526655314,71190887830720333),(344604553604916212,344869090411386463),(3597886077638097,3886116453789807),(-13935491528299065,-13647261152147355),(-7534522176590841,-7334798065236749),(-14361341137461124,-14073110761309414),(-9106757289762995,-8818526913611285),(-5439393586742557,-3417015353110497),(-2152720621883098,0)]⟩
def f24585 : AnnotatedLeaf := [⟨⟨11258374112913149,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨14051608347131112,[2, 7, 1, 3, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9486780517415460,[12, 0, 9, 6, 2, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨37260831060468214,[4, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩]
def t24585 : CornerProof.Search := .done
def c24692 : Cut := ⟨24692,[(71067360526655314,71331897332953441),(344604553604916212,344857067785495492),(3597886077638097,3886116453789807),(-13935491528299065,-13842846050250301),(-7534522176590841,-7399977137723148),(-14278408165199213,-14108427115613508),(-9014517604135471,-8879972565267777),(-3128784976958787,-2719696793371279),(-2152720621883098,0)]⟩
def f24692 : AnnotatedLeaf := [⟨⟨233410616165729,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨3508645161822843,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨13814312255427392,[4, 0, 6, 2, 7, 10, 1, 11]⟩,(.rotate 2 .terminal)⟩,⟨⟨54501226004511970,[4, 0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.rotate 2 .terminal)⟩]
def t24692 : CornerProof.Search := .done
def c24699 : Cut := ⟨24699,[(71067360526655314,71331897332953441),(344604553604916212,344857067785495492),(3597886077638097,3886116453789807),(-13935491528299065,-13842846050250301),(-7534522176590841,-7399977137723148),(-14108427115613508,-14073110761309414),(-9106757289762995,-8818526913611285),(-3128784976958787,-2719696793371279),(-2152720621883098,0)]⟩
def f24699 : AnnotatedLeaf := [⟨⟨4681437481225725,[0, 6, 2, 7, 10, 1, 5, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20070908984727144,[2, 7, 10, 1, 11, 5, 4, 0, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨3986583796074977,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,.terminal⟩,⟨⟨43318663775900087,[4, 0, 6, 2, 7, 10, 1, 11, 8]⟩,(.rotate 2 .terminal)⟩]
def t24699 : CornerProof.Search := .done
def cuts : List Cut := [c21707,c21716,c21723,c21730,c21738,c21743,c21744,c21745,c21756,c21758,c21761,c21769,c21803,c21842,c21844,c24585,c24692,c24699]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21707,t21707,c21707.box),(f21716,t21716,c21716.box),(f21723,t21723,c21723.box),(f21730,t21730,c21730.box),(f21738,t21738,c21738.box),(f21743,t21743,c21743.box),(f21744,t21744,c21744.box),(f21745,t21745,c21745.box),(f21756,t21756,c21756.box),(f21758,t21758,c21758.box),(f21761,t21761,c21761.box),(f21769,t21769,c21769.box),(f21803,t21803,c21803.box),(f21842,t21842,c21842.box),(f21844,t21844,c21844.box),(f24585,t24585,c24585.box),(f24692,t24692,c24692.box),(f24699,t24699,c24699.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21707 : FifthStrict.CornerKernel.rawCheck f21707 t21707 c21707.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21707 : StrictCut c21707 := physical c21707 f21707 t21707 check21707
theorem check21716 : FifthStrict.CornerKernel.rawCheck f21716 t21716 c21716.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21716 : StrictCut c21716 := physical c21716 f21716 t21716 check21716
theorem check21723 : FifthStrict.CornerKernel.rawCheck f21723 t21723 c21723.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21723 : StrictCut c21723 := physical c21723 f21723 t21723 check21723
theorem check21730 : FifthStrict.CornerKernel.rawCheck f21730 t21730 c21730.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21730 : StrictCut c21730 := physical c21730 f21730 t21730 check21730
theorem check21738 : FifthStrict.CornerKernel.rawCheck f21738 t21738 c21738.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21738 : StrictCut c21738 := physical c21738 f21738 t21738 check21738
theorem check21743 : FifthStrict.CornerKernel.rawCheck f21743 t21743 c21743.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21743 : StrictCut c21743 := physical c21743 f21743 t21743 check21743
theorem check21744 : FifthStrict.CornerKernel.rawCheck f21744 t21744 c21744.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21744 : StrictCut c21744 := physical c21744 f21744 t21744 check21744
theorem check21745 : FifthStrict.CornerKernel.rawCheck f21745 t21745 c21745.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21745 : StrictCut c21745 := physical c21745 f21745 t21745 check21745
theorem check21756 : FifthStrict.CornerKernel.rawCheck f21756 t21756 c21756.box = true := check_of_batch batchCheckOK 8 rfl
theorem area21756 : StrictCut c21756 := physical c21756 f21756 t21756 check21756
theorem check21758 : FifthStrict.CornerKernel.rawCheck f21758 t21758 c21758.box = true := check_of_batch batchCheckOK 9 rfl
theorem area21758 : StrictCut c21758 := physical c21758 f21758 t21758 check21758
theorem check21761 : FifthStrict.CornerKernel.rawCheck f21761 t21761 c21761.box = true := check_of_batch batchCheckOK 10 rfl
theorem area21761 : StrictCut c21761 := physical c21761 f21761 t21761 check21761
theorem check21769 : FifthStrict.CornerKernel.rawCheck f21769 t21769 c21769.box = true := check_of_batch batchCheckOK 11 rfl
theorem area21769 : StrictCut c21769 := physical c21769 f21769 t21769 check21769
theorem check21803 : FifthStrict.CornerKernel.rawCheck f21803 t21803 c21803.box = true := check_of_batch batchCheckOK 12 rfl
theorem area21803 : StrictCut c21803 := physical c21803 f21803 t21803 check21803
theorem check21842 : FifthStrict.CornerKernel.rawCheck f21842 t21842 c21842.box = true := check_of_batch batchCheckOK 13 rfl
theorem area21842 : StrictCut c21842 := physical c21842 f21842 t21842 check21842
theorem check21844 : FifthStrict.CornerKernel.rawCheck f21844 t21844 c21844.box = true := check_of_batch batchCheckOK 14 rfl
theorem area21844 : StrictCut c21844 := physical c21844 f21844 t21844 check21844
theorem check24585 : FifthStrict.CornerKernel.rawCheck f24585 t24585 c24585.box = true := check_of_batch batchCheckOK 15 rfl
theorem area24585 : StrictCut c24585 := physical c24585 f24585 t24585 check24585
theorem check24692 : FifthStrict.CornerKernel.rawCheck f24692 t24692 c24692.box = true := check_of_batch batchCheckOK 16 rfl
theorem area24692 : StrictCut c24692 := physical c24692 f24692 t24692 check24692
theorem check24699 : FifthStrict.CornerKernel.rawCheck f24699 t24699 c24699.box = true := check_of_batch batchCheckOK 17 rfl
theorem area24699 : StrictCut c24699 := physical c24699 f24699 t24699 check24699
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21707
  · exact area21716
  · exact area21723
  · exact area21730
  · exact area21738
  · exact area21743
  · exact area21744
  · exact area21745
  · exact area21756
  · exact area21758
  · exact area21761
  · exact area21769
  · exact area21803
  · exact area21842
  · exact area21844
  · exact area24585
  · exact area24692
  · exact area24699
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0519
