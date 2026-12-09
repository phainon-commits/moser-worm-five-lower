import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0578
def c33032 : Cut := ⟨33032,[(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,3537118876014220),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f33032 : AnnotatedLeaf := [⟨⟨23553202369118093,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11103578753318194,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12717413558098269,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨24683399357393378,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t33032 : CornerProof.Search := .done
def c33036 : Cut := ⟨33036,[(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-5919981710178518,-5381801554707744),(-679924198342820,0),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33036 : AnnotatedLeaf := [⟨⟨26434894601387813,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4540798207371071,[0, 9, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨39467285174340582,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨1614616054828468,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t33036 : CornerProof.Search := .done
def c33040 : Cut := ⟨33040,[(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f33040 : AnnotatedLeaf := [⟨⟨15585499071992424,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7158456331495467,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17155419602679017,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32158219031761026,[2, 7, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t33040 : CornerProof.Search := .done
def c33043 : Cut := ⟨33043,[(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33043 : AnnotatedLeaf := [⟨⟨26434894601387813,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4540798207371071,[0, 9, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨39467285174340582,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨1614616054828468,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t33043 : CornerProof.Search := .done
def c33047 : Cut := ⟨33047,[(56593902016227524,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33047 : AnnotatedLeaf := [⟨⟨20996681318035597,[0, 9, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22443480712726879,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3022631025989587,[0, 9, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25594800981175871,[0, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def t33047 : CornerProof.Search := .done
def c33056 : Cut := ⟨33056,[(58362461454234633,58951981266903670),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33056 : AnnotatedLeaf := [⟨⟨2200661834032561,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26661722369155075,[0, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨4389035326278153,[2, 7, 10, 1, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨38806174508462146,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33056 : CornerProof.Search := .done
def c33058 : Cut := ⟨33058,[(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(0,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33058 : AnnotatedLeaf := [⟨⟨7217886271741698,[2, 10, 1, 8, 5, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨15096908319317114,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11961333352605775,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37781466094263347,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t33058 : CornerProof.Search := .done
def c33059 : Cut := ⟨33059,[(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,5305678314021330),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-339962099171410,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33059 : AnnotatedLeaf := [⟨⟨19003155016644703,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21442694910815467,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4688619966026644,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26923124144441119,[0, 9, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t33059 : CornerProof.Search := .done
def c33060 : Cut := ⟨33060,[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33060 : AnnotatedLeaf := [⟨⟨17575967537322725,[0, 9, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15211205483422414,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25456786693414424,[0, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13813634323768371,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t33060 : CornerProof.Search := .done
def c33070 : Cut := ⟨33070,[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(6119317785085375,6799241983428195),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33070 : AnnotatedLeaf := [⟨⟨8484583323409628,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20222944959712431,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17085680749959635,[0, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26264385004846240,[0, 9, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t33070 : CornerProof.Search := .done
def c33079 : Cut := ⟨33079,[(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33079 : AnnotatedLeaf := [⟨⟨7564797614636237,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨5694747403078834,[2, 10, 1, 8, 5, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18501333412244544,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40296715607968319,[0, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t33079 : CornerProof.Search := .done
def c33081 : Cut := ⟨33081,[(61310060517579817,62489100142917890),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-4903561067685538),(0,1359848396685639),(-2152720621883098,-297264236716246)]⟩
def f33081 : AnnotatedLeaf := [⟨⟨16693397478634899,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3528980459870047,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20313444686138050,[0, 9, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31521771413284938,[0, 2, 7, 10, 1, 11, 8, 4, 5]⟩,.terminal⟩]
def t33081 : CornerProof.Search := .done
def c33082 : Cut := ⟨33082,[(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33082 : AnnotatedLeaf := [⟨⟨11627802012445747,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12251478287069741,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12482294901674288,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35696018836738158,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩]
def t33082 : CornerProof.Search := .done
def c33083 : Cut := ⟨33083,[(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33083 : AnnotatedLeaf := [⟨⟨12329017302286134,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12759687383337132,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨17643629978412309,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29325259373892359,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩]
def t33083 : CornerProof.Search := .done
def c33085 : Cut := ⟨33085,[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33085 : AnnotatedLeaf := [⟨⟨30245078020551023,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11187704996654737,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10932593299529174,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19692217721192999,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33085 : CornerProof.Search := .done
def c33093 : Cut := ⟨33093,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,10611356628042660),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33093 : AnnotatedLeaf := [⟨⟨11627802012445747,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12251478287069741,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12482294901674288,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35696018836738158,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t33093 : CornerProof.Search := .done
def c33097 : Cut := ⟨33097,[(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(6119317785085375,6459279884256785),(-5381801554707744,-4305441243766195),(-339962099171410,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33097 : AnnotatedLeaf := [⟨⟨30245078020551023,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11187704996654737,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10932593299529174,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19692217721192999,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33097 : CornerProof.Search := .done
def c33098 : Cut := ⟨33098,[(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33098 : AnnotatedLeaf := [⟨⟨29276972715436415,[0, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7470425073196657,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨13463921454022143,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21846274795272718,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t33098 : CornerProof.Search := .done
def cuts : List Cut := [c33032,c33036,c33040,c33043,c33047,c33056,c33058,c33059,c33060,c33070,c33079,c33081,c33082,c33083,c33085,c33093,c33097,c33098]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33032,t33032,c33032.box),(f33036,t33036,c33036.box),(f33040,t33040,c33040.box),(f33043,t33043,c33043.box),(f33047,t33047,c33047.box),(f33056,t33056,c33056.box),(f33058,t33058,c33058.box),(f33059,t33059,c33059.box),(f33060,t33060,c33060.box),(f33070,t33070,c33070.box),(f33079,t33079,c33079.box),(f33081,t33081,c33081.box),(f33082,t33082,c33082.box),(f33083,t33083,c33083.box),(f33085,t33085,c33085.box),(f33093,t33093,c33093.box),(f33097,t33097,c33097.box),(f33098,t33098,c33098.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33032 : FifthStrict.CornerKernel.rawCheck f33032 t33032 c33032.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33032 : StrictCut c33032 := physical c33032 f33032 t33032 check33032
theorem check33036 : FifthStrict.CornerKernel.rawCheck f33036 t33036 c33036.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33036 : StrictCut c33036 := physical c33036 f33036 t33036 check33036
theorem check33040 : FifthStrict.CornerKernel.rawCheck f33040 t33040 c33040.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33040 : StrictCut c33040 := physical c33040 f33040 t33040 check33040
theorem check33043 : FifthStrict.CornerKernel.rawCheck f33043 t33043 c33043.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33043 : StrictCut c33043 := physical c33043 f33043 t33043 check33043
theorem check33047 : FifthStrict.CornerKernel.rawCheck f33047 t33047 c33047.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33047 : StrictCut c33047 := physical c33047 f33047 t33047 check33047
theorem check33056 : FifthStrict.CornerKernel.rawCheck f33056 t33056 c33056.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33056 : StrictCut c33056 := physical c33056 f33056 t33056 check33056
theorem check33058 : FifthStrict.CornerKernel.rawCheck f33058 t33058 c33058.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33058 : StrictCut c33058 := physical c33058 f33058 t33058 check33058
theorem check33059 : FifthStrict.CornerKernel.rawCheck f33059 t33059 c33059.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33059 : StrictCut c33059 := physical c33059 f33059 t33059 check33059
theorem check33060 : FifthStrict.CornerKernel.rawCheck f33060 t33060 c33060.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33060 : StrictCut c33060 := physical c33060 f33060 t33060 check33060
theorem check33070 : FifthStrict.CornerKernel.rawCheck f33070 t33070 c33070.box = true := check_of_batch batchCheckOK 9 rfl
theorem area33070 : StrictCut c33070 := physical c33070 f33070 t33070 check33070
theorem check33079 : FifthStrict.CornerKernel.rawCheck f33079 t33079 c33079.box = true := check_of_batch batchCheckOK 10 rfl
theorem area33079 : StrictCut c33079 := physical c33079 f33079 t33079 check33079
theorem check33081 : FifthStrict.CornerKernel.rawCheck f33081 t33081 c33081.box = true := check_of_batch batchCheckOK 11 rfl
theorem area33081 : StrictCut c33081 := physical c33081 f33081 t33081 check33081
theorem check33082 : FifthStrict.CornerKernel.rawCheck f33082 t33082 c33082.box = true := check_of_batch batchCheckOK 12 rfl
theorem area33082 : StrictCut c33082 := physical c33082 f33082 t33082 check33082
theorem check33083 : FifthStrict.CornerKernel.rawCheck f33083 t33083 c33083.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33083 : StrictCut c33083 := physical c33083 f33083 t33083 check33083
theorem check33085 : FifthStrict.CornerKernel.rawCheck f33085 t33085 c33085.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33085 : StrictCut c33085 := physical c33085 f33085 t33085 check33085
theorem check33093 : FifthStrict.CornerKernel.rawCheck f33093 t33093 c33093.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33093 : StrictCut c33093 := physical c33093 f33093 t33093 check33093
theorem check33097 : FifthStrict.CornerKernel.rawCheck f33097 t33097 c33097.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33097 : StrictCut c33097 := physical c33097 f33097 t33097 check33097
theorem check33098 : FifthStrict.CornerKernel.rawCheck f33098 t33098 c33098.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33098 : StrictCut c33098 := physical c33098 f33098 t33098 check33098
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33032
  · exact area33036
  · exact area33040
  · exact area33043
  · exact area33047
  · exact area33056
  · exact area33058
  · exact area33059
  · exact area33060
  · exact area33070
  · exact area33079
  · exact area33081
  · exact area33082
  · exact area33083
  · exact area33085
  · exact area33093
  · exact area33097
  · exact area33098
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0578
