import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0736
def c26662 : Cut := ⟨26662,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-19037877553598949,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,1076360310941548)]⟩
def f26662 : AnnotatedLeaf := [⟨⟨14584098907034245,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨877846395168263,[4, 9, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7738557217276904,[4, 9, 6, 2, 1, 11, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13038348294827824,[4, 0, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12774455587235205,[2, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23044287636385491,[2, 7, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t26662 : CornerProof.Search := .done
theorem check26662 : FifthStrict.CornerKernel.rawCheck f26662 t26662 c26662.box = true := by decide +kernel
theorem area26662 : StrictCut c26662 := physical c26662 f26662 t26662 check26662
def c26726 : Cut := ⟨26726,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]⟩
def f26726 : AnnotatedLeaf := [⟨⟨8576414610691888,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨27206677433485695,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17798510444720754,[4, 12, 0, 9, 2, 1, 11, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3915791825534523,[2, 10, 1, 8, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8056558772922697,[2, 7, 10, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6503640950572376,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t26726 : CornerProof.Search := .done
theorem check26726 : FifthStrict.CornerKernel.rawCheck f26726 t26726 c26726.box = true := by decide +kernel
theorem area26726 : StrictCut c26726 := physical c26726 f26726 t26726 check26726
def c26796 : Cut := ⟨26796,[(56593902016227524,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-4305441243766195,0)]⟩
def f26796 : AnnotatedLeaf := [⟨⟨19257158251801181,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18808574724929949,[2, 10, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨15316929826546743,[0, 9, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10519816416114486,[2, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨7521449848168449,[2, 10, 11, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨633664970367125,[2, 3, 1, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩]
def t26796 : CornerProof.Search := .done
theorem check26796 : FifthStrict.CornerKernel.rawCheck f26796 t26796 c26796.box = true := by decide +kernel
theorem area26796 : StrictCut c26796 := physical c26796 f26796 t26796 check26796
def c26806 : Cut := ⟨26806,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(0,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f26806 : AnnotatedLeaf := [⟨⟨23823935647957188,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13080533463428073,[0, 9, 2, 1, 11, 8, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19246304773625696,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9417438764679383,[0, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5165250465060009,[0, 9, 2, 1, 11, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1324130923177585,[0, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t26806 : CornerProof.Search := .done
theorem check26806 : FifthStrict.CornerKernel.rawCheck f26806 t26806 c26806.box = true := by decide +kernel
theorem area26806 : StrictCut c26806 := physical c26806 f26806 t26806 check26806
def c26813 : Cut := ⟨26813,[(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,8159090380113834),(-10763603109415486,-10494513031680099),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26813 : AnnotatedLeaf := [⟨⟨19257158251801181,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18808574724929949,[2, 10, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨15316929826546743,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨10519816416114486,[2, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨7521449848168449,[2, 10, 11, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨633664970367125,[2, 3, 1, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩]
def t26813 : CornerProof.Search := .done
theorem check26813 : FifthStrict.CornerKernel.rawCheck f26813 t26813 c26813.box = true := by decide +kernel
theorem area26813 : StrictCut c26813 := physical c26813 f26813 t26813 check26813
def c26900 : Cut := ⟨26900,[(56593902016227524,61310060517579817),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26900 : AnnotatedLeaf := [⟨⟨8292595663928358,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6368104068447906,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6817521085509376,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13078010740141339,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21121685246905526,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16379677232995428,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26900 : CornerProof.Search := .done
theorem check26900 : FifthStrict.CornerKernel.rawCheck f26900 t26900 c26900.box = true := by decide +kernel
theorem area26900 : StrictCut c26900 := physical c26900 f26900 t26900 check26900
def c26914 : Cut := ⟨26914,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26914 : AnnotatedLeaf := [⟨⟨267572616862542,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨19141183355636987,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨105978418200906,[0, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨31929556290699866,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10854794804916650,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9758508551610982,[0, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t26914 : CornerProof.Search := .done
theorem check26914 : FifthStrict.CornerKernel.rawCheck f26914 t26914 c26914.box = true := by decide +kernel
theorem area26914 : StrictCut c26914 := physical c26914 f26914 t26914 check26914
def c26916 : Cut := ⟨26916,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-4843621399236970,-4574531321501583),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f26916 : AnnotatedLeaf := [⟨⟨28375898742626909,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5119849353002715,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨10447290581383209,[0, 9, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7730454837500043,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨17663601299397072,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2720499224017985,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t26916 : CornerProof.Search := .done
theorem check26916 : FifthStrict.CornerKernel.rawCheck f26916 t26916 c26916.box = true := by decide +kernel
theorem area26916 : StrictCut c26916 := physical c26916 f26916 t26916 check26916
def c26920 : Cut := ⟨26920,[(61310060517579817,66026219018932111),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26920 : AnnotatedLeaf := [⟨⟨8786641263626842,[0, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨785821569764831,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11306152332985561,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16981498943750877,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1208317941751325,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32989161986048498,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26920 : CornerProof.Search := .done
theorem check26920 : FifthStrict.CornerKernel.rawCheck f26920 t26920 c26920.box = true := by decide +kernel
theorem area26920 : StrictCut c26920 := physical c26920 f26920 t26920 check26920
def c26926 : Cut := ⟨26926,[(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,17848010206499012),(-6458161865649292,-5381801554707744),(9348957727213768,9518938776799473),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f26926 : AnnotatedLeaf := [⟨⟨13107865642503133,[0, 9, 2, 10, 3, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨12587969020655573,[7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12925157559982068,[0, 9, 2, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3804808138820763,[0, 9, 7, 10, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23430851840586625,[0, 9, 6, 2, 10, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨6200941835379771,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26926 : CornerProof.Search := .done
theorem check26926 : FifthStrict.CornerKernel.rawCheck f26926 t26926 c26926.box = true := by decide +kernel
theorem area26926 : StrictCut c26926 := physical c26926 f26926 t26926 check26926
def c26937 : Cut := ⟨26937,[(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(3537118876014220,10611356628042660),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(6799241983428195,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]⟩
def f26937 : AnnotatedLeaf := [⟨⟨2179732059526560,[0, 9, 7, 10, 3, 1, 4, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17182138270317904,[0, 9, 2, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9297337932155610,[0, 9, 2, 10, 3, 1, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8531882072251312,[0, 7, 10, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13256560306852882,[0, 9, 7, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨21609943396823666,[0, 9, 7, 10, 3, 11, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t26937 : CornerProof.Search := .done
theorem check26937 : FifthStrict.CornerKernel.rawCheck f26937 t26937 c26937.box = true := by decide +kernel
theorem area26937 : StrictCut c26937 := physical c26937 f26937 t26937 check26937
def c27046 : Cut := ⟨27046,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10225422953944712,-9687242798473938),(-5439393586742557,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f27046 : AnnotatedLeaf := [⟨⟨11620060648945470,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2907954967957927,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7494413910943012,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨15672492764122534,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1919840782188461,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨32442830963770529,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t27046 : CornerProof.Search := .done
theorem check27046 : FifthStrict.CornerKernel.rawCheck f27046 t27046 c27046.box = true := by decide +kernel
theorem area27046 : StrictCut c27046 := physical c27046 f27046 t27046 check27046
def c27090 : Cut := ⟨27090,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f27090 : AnnotatedLeaf := [⟨⟨5380185519046254,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨23504237456082672,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18482489540268758,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4299107957711012,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11605283005502578,[2, 7, 1, 12, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨8786290559316659,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t27090 : CornerProof.Search := .done
theorem check27090 : FifthStrict.CornerKernel.rawCheck f27090 t27090 c27090.box = true := by decide +kernel
theorem area27090 : StrictCut c27090 := physical c27090 f27090 t27090 check27090
def c27130 : Cut := ⟨27130,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7803612254326228),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f27130 : AnnotatedLeaf := [⟨⟨15434089565729703,[6, 2, 7, 1, 11, 3, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3113891176205088,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7796409233111007,[6, 2, 7, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨26581199403573699,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13401608424598746,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨5730396234709689,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t27130 : CornerProof.Search := .done
theorem check27130 : FifthStrict.CornerKernel.rawCheck f27130 t27130 c27130.box = true := by decide +kernel
theorem area27130 : StrictCut c27130 := physical c27130 f27130 t27130 check27130
def c27152 : Cut := ⟨27152,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,10611356628042660),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f27152 : AnnotatedLeaf := [⟨⟨3133670697538123,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16796237068039513,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨17846571256878473,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3967962384393320,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15173346063226917,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15139806567851587,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27152 : CornerProof.Search := .done
theorem check27152 : FifthStrict.CornerKernel.rawCheck f27152 t27152 c27152.box = true := by decide +kernel
theorem area27152 : StrictCut c27152 := physical c27152 f27152 t27152 check27152
def c27157 : Cut := ⟨27157,[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f27157 : AnnotatedLeaf := [⟨⟨5273233746865083,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2502201754406898,[4, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24550990814843511,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1279396849547030,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29662346312011261,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8789424560254151,[0, 9, 6, 2, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t27157 : CornerProof.Search := .done
theorem check27157 : FifthStrict.CornerKernel.rawCheck f27157 t27157 c27157.box = true := by decide +kernel
theorem area27157 : StrictCut c27157 := physical c27157 f27157 t27157 check27157
def c27244 : Cut := ⟨27244,[(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f27244 : AnnotatedLeaf := [⟨⟨15439870674441772,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨10219074535794781,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11292715321079744,[0, 6, 2, 1, 11, 3, 8, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨10041905592585005,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11036662047372887,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14027365866653744,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t27244 : CornerProof.Search := .done
theorem check27244 : FifthStrict.CornerKernel.rawCheck f27244 t27244 c27244.box = true := by decide +kernel
theorem area27244 : StrictCut c27244 := physical c27244 f27244 t27244 check27244
def c27251 : Cut := ⟨27251,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-5112711476972357),(-5439393586742557,-2719696793371279),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f27251 : AnnotatedLeaf := [⟨⟨16992843780406646,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨6693664752575760,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1600982615522287,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6265593212052886,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12078166382774199,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨28426343294596155,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t27251 : CornerProof.Search := .done
theorem check27251 : FifthStrict.CornerKernel.rawCheck f27251 t27251 c27251.box = true := by decide +kernel
theorem area27251 : StrictCut c27251 := physical c27251 f27251 t27251 check27251
def cuts : List Cut := [c26662,c26726,c26796,c26806,c26813,c26900,c26914,c26916,c26920,c26926,c26937,c27046,c27090,c27130,c27152,c27157,c27244,c27251]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26662
  · exact area26726
  · exact area26796
  · exact area26806
  · exact area26813
  · exact area26900
  · exact area26914
  · exact area26916
  · exact area26920
  · exact area26926
  · exact area26937
  · exact area27046
  · exact area27090
  · exact area27130
  · exact area27152
  · exact area27157
  · exact area27244
  · exact area27251
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0736
