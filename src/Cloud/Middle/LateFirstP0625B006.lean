import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0625B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(62489100142917890,63668139768255964),(314803579965265592,318340698841279812),(0,3537118876014220),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-10763603109415486,-9112872436973553),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(62489100142917890,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-10763603109415486,-8988194784889428),(2719696793371278,4079545190056917),(-1076360310941549,0)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(62489100142917890,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-10763603109415486,-8979049955630075),(4079545190056917,5439393586742556),(-1076360310941549,0)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(62489100142917890,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8690991076552173),(0,2719696793371278),(-2152720621883098,0)]
def boxR03L : Box := [(62489100142917890,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-5919981710178518,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8690991076552173),(0,2719696793371278),(-2152720621883098,0)]
def boxR03LL : Box := [(62489100142917890,63078619955586927),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-5919981710178518,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8690991076552173),(0,2719696793371278),(-2152720621883098,0)]
def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 4]⟩,.terminal⟩] .done
def boxR03LR : Box := [(63078619955586927,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-5919981710178518,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8690991076552173),(0,2719696793371278),(-2152720621883098,0)]
def boxR03LRL : Box := [(63078619955586927,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-5919981710178518,-5650891632443131),(8159090380113834,10878787173485113),(-10763603109415486,-8690991076552173),(0,2719696793371278),(-2152720621883098,0)]
def boxR03LRLL : Box := [(63078619955586927,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-5919981710178518,-5650891632443131),(8159090380113834,9518938776799473),(-10763603109415486,-8690991076552173),(0,2719696793371278),(-2152720621883098,0)]
def ruleR03LRLL : FullHigh.Rule := .corner [⟨⟨50066337514084608,[3, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨21991256523843328,[3, 4, 12, 0, 9, 6, 2]⟩,.terminal⟩] .done
def boxR03LRLR : Box := [(63078619955586927,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-5919981710178518,-5650891632443131),(9518938776799473,10878787173485113),(-10763603109415486,-8690991076552173),(0,2719696793371278),(-2152720621883098,0)]
def boxR03LRLRL : Box := [(63078619955586927,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-5919981710178518,-5650891632443131),(9518938776799473,10878787173485113),(-10763603109415486,-8690991076552173),(0,1359848396685639),(-2152720621883098,0)]
def ruleR03LRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR03LRLRR : Box := [(63078619955586927,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-5919981710178518,-5650891632443131),(9518938776799473,10878787173485113),(-10763603109415486,-8690991076552173),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def boxR03LRLRRL : Box := [(63078619955586927,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,17848010206499012),(-5919981710178518,-5650891632443131),(9518938776799473,10878787173485113),(-10763603109415486,-8690991076552173),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def boxR03LRLRRLL : Box := [(63078619955586927,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,17848010206499012),(-5919981710178518,-5650891632443131),(9518938776799473,10878787173485113),(-10763603109415486,-8690991076552173),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]
def boxR03LRLRRLLL : Box := [(63078619955586927,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,17848010206499012),(-5919981710178518,-5650891632443131),(9518938776799473,10878787173485113),(-10763603109415486,-9727297092983830),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]
def ruleR03LRLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR03LRLRRLLR : Box := [(63078619955586927,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,17848010206499012),(-5919981710178518,-5650891632443131),(9518938776799473,10878787173485113),(-9727297092983830,-8690991076552173),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]
def ruleR03LRLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR03LRLRRLR : Box := [(63078619955586927,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,17848010206499012),(-5919981710178518,-5650891632443131),(9518938776799473,10878787173485113),(-10763603109415486,-8690991076552173),(1359848396685639,2719696793371278),(-1076360310941549,0)]
def boxR03LRLRRLRL : Box := [(63078619955586927,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,17848010206499012),(-5919981710178518,-5650891632443131),(9518938776799473,10878787173485113),(-10763603109415486,-9727297092983830),(1359848396685639,2719696793371278),(-1076360310941549,0)]
def ruleR03LRLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done
def boxR03LRLRRLRR : Box := [(63078619955586927,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,17848010206499012),(-5919981710178518,-5650891632443131),(9518938776799473,10878787173485113),(-9727297092983830,-8690991076552173),(1359848396685639,2719696793371278),(-1076360310941549,0)]
def ruleR03LRLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 5, 12]⟩,.terminal⟩] .done
def boxR03LRLRRR : Box := [(63078619955586927,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17848010206499012,18017991256084717),(-5919981710178518,-5650891632443131),(9518938776799473,10878787173485113),(-10763603109415486,-8690991076552173),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def ruleR03LRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 4]⟩,.terminal⟩] .done
def boxR03LRR : Box := [(63078619955586927,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-5650891632443131,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8690991076552173),(0,2719696793371278),(-2152720621883098,0)]
def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 4]⟩,.terminal⟩] .done
def boxR03R : Box := [(62489100142917890,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(18017991256084717,18357953355256127),(-5919981710178518,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8690991076552173),(0,2719696793371278),(-2152720621883098,0)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 4]⟩,.terminal⟩] .done
def boxR04 : Box := [(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8839014578456653,9178976677628063),(-10763603109415486,-9736840761026183),(4759469388399736,5439393586742556),(-2152720621883098,-1076360310941549)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨1138136760538624,[0, 6, 2, 3, 5]⟩,.terminal⟩,⟨⟨53408156058501120,[0, 6, 7, 3, 5]⟩,.terminal⟩,⟨⟨17511301218888192,[0, 2, 10, 3, 5]⟩,.terminal⟩] .done
def boxR05 : Box := [(63668139768255964,66026219018932111),(313035020527258482,313919300246262037),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9178976677628063,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨10045588213291264,[3, 5, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨18388425898734848,[0, 7, 3, 5]⟩,.terminal⟩,⟨⟨40070318155768064,[0, 6, 7, 3, 5]⟩,.terminal⟩,⟨⟨3553261770133760,[0, 2, 3, 5, 12]⟩,.terminal⟩] (.branch (0,0) (.branch (2,0) .done .done) .done)
def boxR06 : Box := [(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-11316483014069998,-10763603109415486),(1359848396685639,2719696793371278),(-1076360310941549,-807270233206162)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR07 : Box := [(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-11704552789640960,-10763603109415486),(0,2719696793371278),(-1076360310941549,0)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR08 : Box := [(64257659580925000,64847179393594037),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(18357953355256127,18527934404841832),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-11511525627308099,-10763603109415486),(0,2719696793371278),(-2152720621883098,-176612442411020)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done
def boxR09 : Box := [(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-10763603109415486,-9330332167716854),(0,2719696793371278),(-2152720621883098,0)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done
def boxR10 : Box := [(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(0,3537118876014220),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-10763603109415486,-9396310983121743),(2719696793371278,5439393586742556),(-2152720621883098,-339774614318922)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR11 : Box := [(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(0,3537118876014220),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-10667587806511828,-9268265359092285),(0,2719696793371278),(-2152720621883098,-766336115473065)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 4, 12]⟩,.terminal⟩] .done
def boxR12 : Box := [(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(0,3537118876014220),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-10669231440231833,-9344641364740906),(2719696793371278,5439393586742556),(-2152720621883098,-263673868679526)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR13 : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8118627519045748,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-9270257751567434),(2719696793371278,4079545190056917),(-1076360310941549,0)]
def boxR13L : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-8118627519045748,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-9270257751567434),(2719696793371278,4079545190056917),(-1076360310941549,0)]
def boxR13LL : Box := [(66026219018932111,67205258644270184),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-8118627519045748,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-9270257751567434),(2719696793371278,4079545190056917),(-1076360310941549,0)]
def ruleR13LL : FullHigh.Rule := .corner [⟨⟨35990626155171840,[2, 3, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨32435130552378880,[0, 6, 2, 3, 5]⟩,.terminal⟩,⟨⟨3631837330377216,[0, 2, 3, 5, 12]⟩,.terminal⟩] .done
def boxR13LR : Box := [(67205258644270184,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-8118627519045748,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-9270257751567434),(2719696793371278,4079545190056917),(-1076360310941549,0)]
def ruleR13LR : FullHigh.Rule := .corner [⟨⟨25103556174891776,[5, 0, 6, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨35636460467332608,[0, 6, 7, 3, 5]⟩,.terminal⟩,⟨⟨11317577395703552,[0, 6, 2, 3, 5]⟩,.terminal⟩] .done
def boxR13R : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(18017991256084717,18357953355256127),(-8118627519045748,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-9270257751567434),(2719696793371278,4079545190056917),(-1076360310941549,0)]
def ruleR13R : FullHigh.Rule := .corner [⟨⟨25103556174891776,[5, 0, 6, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨35636460467332608,[0, 6, 7, 3, 5]⟩,.terminal⟩,⟨⟨11317577395703552,[0, 6, 2, 3, 5]⟩,.terminal⟩] .done
def boxR14 : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7084948362204745,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-9655804070195188),(4079545190056917,5439393586742556),(-1076360310941549,0)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR15 : Box := [(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5681802538845549),(12238635570170752,13598483966856391),(-11394582637368006,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-219325301852943)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 8, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03LL,boxR03LL),(ruleR03LRLL,boxR03LRLL),(ruleR03LRLRL,boxR03LRLRL),(ruleR03LRLRRLLL,boxR03LRLRRLLL),(ruleR03LRLRRLLR,boxR03LRLRRLLR),(ruleR03LRLRRLRL,boxR03LRLRRLRL),(ruleR03LRLRRLRR,boxR03LRLRRLRR),(ruleR03LRLRRR,boxR03LRLRRR),(ruleR03LRR,boxR03LRR),(ruleR03R,boxR03R),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13LL,boxR13LL),(ruleR13LR,boxR13LR),(ruleR13R,boxR13R),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((625,5149,14,0),boxR00),((625,5149,17,0),boxR01),((625,5149,19,0),boxR02),((625,5151,4,0),boxR03),((625,5193,3,0),boxR04),((625,5195,6,0),boxR05),((625,5214,0,0),boxR06),((625,5214,2,0),boxR07),((625,5215,0,0),boxR08),((625,5215,3,0),boxR09),((625,5215,7,0),boxR10),((625,5218,3,0),boxR11),((625,5218,5,0),boxR12),((625,5287,3,0),boxR13),((625,5287,5,0),boxR14),((625,5420,2,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 625 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 625 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (625,5149,14,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (625,5149,17,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (625,5149,19,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit
theorem geometryR03LRLL : EfficientHigh.check ruleR03LRLL boxR03LRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR03LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLL boxR03LRLL).symm.trans geometryR03LRLL) hit
theorem geometryR03LRLRL : EfficientHigh.check ruleR03LRLRL boxR03LRLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR03LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLRL boxR03LRLRL).symm.trans geometryR03LRLRL) hit
theorem geometryR03LRLRRLLL : EfficientHigh.check ruleR03LRLRRLLL boxR03LRLRRLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR03LRLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLRRLLL boxR03LRLRRLLL).symm.trans geometryR03LRLRRLLL) hit
theorem geometryR03LRLRRLLR : EfficientHigh.check ruleR03LRLRRLLR boxR03LRLRRLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03LRLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLRRLLR boxR03LRLRRLLR).symm.trans geometryR03LRLRRLLR) hit
theorem areaR03LRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRLRRLL 6 hit with left | right
  · exact areaR03LRLRRLLL p w left
  · exact areaR03LRLRRLLR p w right
theorem geometryR03LRLRRLRL : EfficientHigh.check ruleR03LRLRRLRL boxR03LRLRRLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03LRLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLRRLRL boxR03LRLRRLRL).symm.trans geometryR03LRLRRLRL) hit
theorem geometryR03LRLRRLRR : EfficientHigh.check ruleR03LRLRRLRR boxR03LRLRRLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03LRLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLRRLRR boxR03LRLRRLRR).symm.trans geometryR03LRLRRLRR) hit
theorem areaR03LRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRLRRLR 6 hit with left | right
  · exact areaR03LRLRRLRL p w left
  · exact areaR03LRLRRLRR p w right
theorem areaR03LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRLRRL 8 hit with left | right
  · exact areaR03LRLRRLL p w left
  · exact areaR03LRLRRLR p w right
theorem geometryR03LRLRRR : EfficientHigh.check ruleR03LRLRRR boxR03LRLRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLRRR boxR03LRLRRR).symm.trans geometryR03LRLRRR) hit
theorem areaR03LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRLRR 3 hit with left | right
  · exact areaR03LRLRRL p w left
  · exact areaR03LRLRRR p w right
theorem areaR03LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRLR 7 hit with left | right
  · exact areaR03LRLRL p w left
  · exact areaR03LRLRR p w right
theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRL 5 hit with left | right
  · exact areaR03LRLL p w left
  · exact areaR03LRLR p w right
theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 4 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 0 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (625,5151,4,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (625,5193,3,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (625,5195,6,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (625,5214,0,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (625,5214,2,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (625,5215,0,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (625,5215,3,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (625,5215,7,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (625,5218,3,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (625,5218,5,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit
theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit
theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 0 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right
theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right
theorem source_R13 : stationaryView.lookup (625,5287,3,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (625,5287,5,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (625,5420,2,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0625B006
