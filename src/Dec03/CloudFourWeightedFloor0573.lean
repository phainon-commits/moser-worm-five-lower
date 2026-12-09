import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0573
def c32582 : Cut := ⟨32582,[(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(2719696793371278,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]⟩
def f32582 : AnnotatedLeaf := [⟨⟨8158026161507488,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨17235385229432231,[12, 0, 9, 2, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨18063466704602863,[0, 9, 8, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨28600715942385352,[0, 9, 8, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32582 : CornerProof.Search := .done
def c32589 : Cut := ⟨32589,[(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,21222713256085320),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f32589 : AnnotatedLeaf := [⟨⟨11219024181384976,[0, 9, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20283165941008125,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5653266362512243,[0, 9, 2, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨34902137553022590,[0, 9, 8, 3, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32589 : CornerProof.Search := .done
def c32590 : Cut := ⟨32590,[(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,21222713256085320),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f32590 : AnnotatedLeaf := [⟨⟨11219024181384976,[0, 9, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨20283165941008125,[0, 9, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5653266362512243,[0, 9, 2, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨34902137553022590,[0, 9, 8, 3, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32590 : CornerProof.Search := .done
def c32591 : Cut := ⟨32591,[(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-1699810495857050,-1359848396685640),(1076360310941548,2152720621883097)]⟩
def f32591 : AnnotatedLeaf := [⟨⟨2900929856942387,[0, 9, 2, 1, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨11481637578453047,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26184873340935465,[0, 9, 2, 1, 4, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨31490153261597036,[4, 12, 0, 9, 8, 5, 1, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t32591 : CornerProof.Search := .done
def c32608 : Cut := ⟨32608,[(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f32608 : AnnotatedLeaf := [⟨⟨8142669959499395,[0, 7, 2, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7061716266249259,[0, 7, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20454549215422858,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36398658596756422,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t32608 : CornerProof.Search := .done
def c32609 : Cut := ⟨32609,[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-7648864607962105,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]⟩
def f32609 : AnnotatedLeaf := [⟨⟨26280426250258182,[0, 9, 2, 10, 3, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨6597710908106151,[2, 10, 1, 4, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨17589301146581097,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21590155732982504,[0, 9, 8, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t32609 : CornerProof.Search := .done
def c32615 : Cut := ⟨32615,[(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f32615 : AnnotatedLeaf := [⟨⟨8142669959499395,[0, 7, 2, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7061716266249259,[0, 7, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20454549215422858,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36398658596756422,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32615 : CornerProof.Search := .done
def c32618 : Cut := ⟨32618,[(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6205919213687942,-4305441243766195),(1359848396685639,2039772595028458),(-5919981710178518,-5650891632443131),(0,2719696793371278),(-2152720621883098,0)]⟩
def f32618 : AnnotatedLeaf := [⟨⟨3388422611096656,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17447334211556294,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21286742821767001,[0, 2, 10, 1, 11, 5, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29935094393507983,[0, 9, 7, 2, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32618 : CornerProof.Search := .done
def c32620 : Cut := ⟨32620,[(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-7265432098855454,-6996342021120067),(6119317785085375,8105135455138086),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1181997464377091)]⟩
def f32620 : AnnotatedLeaf := [⟨⟨29905003760851087,[2, 8, 10, 1, 6, 12, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5856158347727926,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10774174307974645,[0, 9, 2, 3, 1, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25522257621374275,[0, 7, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t32620 : CornerProof.Search := .done
def c32624 : Cut := ⟨32624,[(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,7958517471031995),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]⟩
def f32624 : AnnotatedLeaf := [⟨⟨15364676758258666,[0, 9, 7, 8, 10, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨27017925898385659,[2, 10, 1, 11, 6, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨4235229616937100,[0, 2, 10, 1, 11, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨25439761764346509,[0, 7, 8, 1, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t32624 : CornerProof.Search := .done
def c32626 : Cut := ⟨32626,[(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f32626 : AnnotatedLeaf := [⟨⟨15500581559818748,[0, 9, 8, 1, 6, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18595060921498698,[0, 7, 8, 10, 11, 6, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17519002965297790,[0, 9, 7, 8, 1, 6, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20442948591312698,[8, 10, 3, 1, 6, 0, 9, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t32626 : CornerProof.Search := .done
def c32627 : Cut := ⟨32627,[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f32627 : AnnotatedLeaf := [⟨⟨21405068834514533,[0, 9, 8, 10, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35028448425504033,[0, 9, 7, 8, 3, 1, 6, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13892125305751724,[2, 10, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨1731951472157644,[0, 9, 8, 10, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t32627 : CornerProof.Search := .done
def c32652 : Cut := ⟨32652,[(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]⟩
def f32652 : AnnotatedLeaf := [⟨⟨16648154532951117,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨9522893477704260,[0, 9, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10982088435894728,[0, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨34904457591377829,[0, 9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t32652 : CornerProof.Search := .done
def c32663 : Cut := ⟨32663,[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(0,4305441243766194)]⟩
def f32663 : AnnotatedLeaf := [⟨⟨18337618179801068,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16716339031309506,[0, 2, 3, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨22715981996964021,[0, 8, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14287654829853338,[0, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t32663 : CornerProof.Search := .done
def c32673 : Cut := ⟨32673,[(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,14148475504056880),(8159090380113834,10878787173485113),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]⟩
def f32673 : AnnotatedLeaf := [⟨⟨15774471857513619,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14912579012803460,[0, 9, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨29286427709866936,[0, 9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12084115457743920,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t32673 : CornerProof.Search := .done
def c32679 : Cut := ⟨32679,[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(3229080932824645,3498171010560032)]⟩
def f32679 : AnnotatedLeaf := [⟨⟨17437917275383936,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6816557524545343,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23182154687300164,[4, 12, 0, 9, 8, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24620964550698492,[0, 9, 8, 2, 5, 3, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t32679 : CornerProof.Search := .done
def c32683 : Cut := ⟨32683,[(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]⟩
def f32683 : AnnotatedLeaf := [⟨⟨17769821992892735,[4, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23077215506902627,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8248506360325123,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22962050177807449,[0, 2, 10, 1, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t32683 : CornerProof.Search := .done
def c32685 : Cut := ⟨32685,[(9432317002704587,10611356628042660),(127336279536511924,134410517288540364),(10611356628042660,11495636347046215),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f32685 : AnnotatedLeaf := [⟨⟨8211708068471136,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27726995592778695,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19233300722224465,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16885589654453638,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩]
def t32685 : CornerProof.Search := .done
def cuts : List Cut := [c32582,c32589,c32590,c32591,c32608,c32609,c32615,c32618,c32620,c32624,c32626,c32627,c32652,c32663,c32673,c32679,c32683,c32685]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32582,t32582,c32582.box),(f32589,t32589,c32589.box),(f32590,t32590,c32590.box),(f32591,t32591,c32591.box),(f32608,t32608,c32608.box),(f32609,t32609,c32609.box),(f32615,t32615,c32615.box),(f32618,t32618,c32618.box),(f32620,t32620,c32620.box),(f32624,t32624,c32624.box),(f32626,t32626,c32626.box),(f32627,t32627,c32627.box),(f32652,t32652,c32652.box),(f32663,t32663,c32663.box),(f32673,t32673,c32673.box),(f32679,t32679,c32679.box),(f32683,t32683,c32683.box),(f32685,t32685,c32685.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32582 : FifthStrict.CornerKernel.rawCheck f32582 t32582 c32582.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32582 : StrictCut c32582 := physical c32582 f32582 t32582 check32582
theorem check32589 : FifthStrict.CornerKernel.rawCheck f32589 t32589 c32589.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32589 : StrictCut c32589 := physical c32589 f32589 t32589 check32589
theorem check32590 : FifthStrict.CornerKernel.rawCheck f32590 t32590 c32590.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32590 : StrictCut c32590 := physical c32590 f32590 t32590 check32590
theorem check32591 : FifthStrict.CornerKernel.rawCheck f32591 t32591 c32591.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32591 : StrictCut c32591 := physical c32591 f32591 t32591 check32591
theorem check32608 : FifthStrict.CornerKernel.rawCheck f32608 t32608 c32608.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32608 : StrictCut c32608 := physical c32608 f32608 t32608 check32608
theorem check32609 : FifthStrict.CornerKernel.rawCheck f32609 t32609 c32609.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32609 : StrictCut c32609 := physical c32609 f32609 t32609 check32609
theorem check32615 : FifthStrict.CornerKernel.rawCheck f32615 t32615 c32615.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32615 : StrictCut c32615 := physical c32615 f32615 t32615 check32615
theorem check32618 : FifthStrict.CornerKernel.rawCheck f32618 t32618 c32618.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32618 : StrictCut c32618 := physical c32618 f32618 t32618 check32618
theorem check32620 : FifthStrict.CornerKernel.rawCheck f32620 t32620 c32620.box = true := check_of_batch batchCheckOK 8 rfl
theorem area32620 : StrictCut c32620 := physical c32620 f32620 t32620 check32620
theorem check32624 : FifthStrict.CornerKernel.rawCheck f32624 t32624 c32624.box = true := check_of_batch batchCheckOK 9 rfl
theorem area32624 : StrictCut c32624 := physical c32624 f32624 t32624 check32624
theorem check32626 : FifthStrict.CornerKernel.rawCheck f32626 t32626 c32626.box = true := check_of_batch batchCheckOK 10 rfl
theorem area32626 : StrictCut c32626 := physical c32626 f32626 t32626 check32626
theorem check32627 : FifthStrict.CornerKernel.rawCheck f32627 t32627 c32627.box = true := check_of_batch batchCheckOK 11 rfl
theorem area32627 : StrictCut c32627 := physical c32627 f32627 t32627 check32627
theorem check32652 : FifthStrict.CornerKernel.rawCheck f32652 t32652 c32652.box = true := check_of_batch batchCheckOK 12 rfl
theorem area32652 : StrictCut c32652 := physical c32652 f32652 t32652 check32652
theorem check32663 : FifthStrict.CornerKernel.rawCheck f32663 t32663 c32663.box = true := check_of_batch batchCheckOK 13 rfl
theorem area32663 : StrictCut c32663 := physical c32663 f32663 t32663 check32663
theorem check32673 : FifthStrict.CornerKernel.rawCheck f32673 t32673 c32673.box = true := check_of_batch batchCheckOK 14 rfl
theorem area32673 : StrictCut c32673 := physical c32673 f32673 t32673 check32673
theorem check32679 : FifthStrict.CornerKernel.rawCheck f32679 t32679 c32679.box = true := check_of_batch batchCheckOK 15 rfl
theorem area32679 : StrictCut c32679 := physical c32679 f32679 t32679 check32679
theorem check32683 : FifthStrict.CornerKernel.rawCheck f32683 t32683 c32683.box = true := check_of_batch batchCheckOK 16 rfl
theorem area32683 : StrictCut c32683 := physical c32683 f32683 t32683 check32683
theorem check32685 : FifthStrict.CornerKernel.rawCheck f32685 t32685 c32685.box = true := check_of_batch batchCheckOK 17 rfl
theorem area32685 : StrictCut c32685 := physical c32685 f32685 t32685 check32685
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32582
  · exact area32589
  · exact area32590
  · exact area32591
  · exact area32608
  · exact area32609
  · exact area32615
  · exact area32618
  · exact area32620
  · exact area32624
  · exact area32626
  · exact area32627
  · exact area32652
  · exact area32663
  · exact area32673
  · exact area32679
  · exact area32683
  · exact area32685
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0573
