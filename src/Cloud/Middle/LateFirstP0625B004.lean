import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0625B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,62489100142917890),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-12296379103297032,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(61310060517579817,62489100142917890),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7279297781388201,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9704194347471359),(0,2719696793371278),(-3229080932824647,-2152720621883098)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(61310060517579817,62489100142917890),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9245466336338685),(0,2719696793371278),(-3229080932824647,-2152720621883098)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-8009227518049544,-7534522176590841),(10198862975142293,10878787173485113),(-11839963420357035,-10860063728250298),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]
def boxR04L : Box := [(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨7987933280925440,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨32084182419173376,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨11943485708713472,[3, 4, 12, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨20041992629115648,[10, 1, 4, 12, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR04R : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR05 : Box := [(56593902016227524,61310060517579817),(318340698841279812,321877817717294032),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]
def boxR05L : Box := [(56593902016227524,58951981266903670),(318340698841279812,321877817717294032),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨7987933280925440,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨32084182419173376,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨11943485708713472,[3, 4, 12, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨20041992629115648,[10, 1, 4, 12, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR05R : Box := [(58951981266903670,61310060517579817),(318340698841279812,321877817717294032),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]
def boxR05RL : Box := [(58951981266903670,61310060517579817),(318340698841279812,321877817717294032),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2690900777353873)]
def ruleR05RL : FullHigh.Rule := .corner [⟨⟨7987933280925440,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨32084182419173376,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨11943485708713472,[3, 4, 12, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨20041992629115648,[10, 1, 4, 12, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR05RR : Box := [(58951981266903670,61310060517579817),(318340698841279812,321877817717294032),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2690900777353873,-2152720621883098)]
def boxR05RRL : Box := [(58951981266903670,60131020892241743),(318340698841279812,321877817717294032),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2690900777353873,-2152720621883098)]
def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨7987933280925440,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨32084182419173376,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨11943485708713472,[3, 4, 12, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨20041992629115648,[10, 1, 4, 12, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR05RRR : Box := [(60131020892241743,61310060517579817),(318340698841279812,321877817717294032),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2690900777353873,-2152720621883098)]
def boxR05RRRL : Box := [(60131020892241743,61310060517579817),(318340698841279812,321877817717294032),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2690900777353873,-2152720621883098)]
def boxR05RRRLL : Box := [(60131020892241743,61310060517579817),(318340698841279812,321877817717294032),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2690900777353873,-2421810699618486)]
def ruleR05RRRLL : FullHigh.Rule := .corner [⟨⟨7987933280925440,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨32084182419173376,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨11943485708713472,[3, 4, 12, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨20041992629115648,[10, 1, 4, 12, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR05RRRLR : Box := [(60131020892241743,61310060517579817),(318340698841279812,321877817717294032),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2421810699618486,-2152720621883098)]
def boxR05RRRLRL : Box := [(60131020892241743,60720540704910780),(318340698841279812,321877817717294032),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2421810699618486,-2152720621883098)]
def ruleR05RRRLRL : FullHigh.Rule := .corner [⟨⟨7987933280925440,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨32084182419173376,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨11943485708713472,[3, 4, 12, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨20041992629115648,[10, 1, 4, 12, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR05RRRLRR : Box := [(60720540704910780,61310060517579817),(318340698841279812,321877817717294032),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2421810699618486,-2152720621883098)]
def ruleR05RRRLRR : FullHigh.Rule := .corner [⟨⟨21674467755707648,[0, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨29626831310953472,[4, 12, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨20756294971266816,[4, 12, 0, 2, 10, 1]⟩,.terminal⟩] .done
def boxR05RRRR : Box := [(60131020892241743,61310060517579817),(318340698841279812,321877817717294032),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2690900777353873,-2152720621883098)]
def ruleR05RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(66026219018932111,70742377520284405),(311266461089251372,312150740808254927),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7256949118597338,-6458161865649292),(4589488338814031,4759469388399736),(-10898148148283180,-10763603109415486),(0,1359848396685639),(-3241587248845869,-2152720621883098)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR07 : Box := [(68384298269608258,70742377520284405),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-12378143575827809,-11839963420357035),(2379734694199868,2719696793371278),(-3229080932824647,-2152720621883098)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨35989041608404224,[1, 5, 12, 0, 9, 6, 7]⟩,.terminal⟩,⟨⟨15326465036239872,[3, 5, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨20742087393283840,[3, 5, 12, 0, 9, 7]⟩,.terminal⟩] .done
def boxR08 : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12109053498092422,-11839963420357035),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]
def boxR08L : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12109053498092422,-11839963420357035),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]
def boxR08LL : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12109053498092422,-11839963420357035),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]
def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 5, 12, 0, 9, 6, 7]⟩,.terminal⟩] .done
def boxR08LR : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12109053498092422,-11839963420357035),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]
def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR08R : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12109053498092422,-11839963420357035),(2379734694199868,2719696793371278),(-1614540466412324,-1076360310941549)]
def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 5, 12, 0, 9, 6, 7]⟩,.terminal⟩] .done
def boxR09 : Box := [(64847179393594037,66026219018932111),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(12238635570170752,12918559768513571),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]
def boxR09L : Box := [(64847179393594037,66026219018932111),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(12238635570170752,12918559768513571),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-10763603109415486,-10494513031680099),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]
def boxR09LL : Box := [(64847179393594037,65436699206263074),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(12238635570170752,12918559768513571),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-10763603109415486,-10494513031680099),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]
def ruleR09LL : FullHigh.Rule := .corner [⟨⟨18353567044136960,[12, 0, 9, 6, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10495494978097408,[5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1771895170109696,[12, 0, 6, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25590222879397376,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3764488256687360,[5, 12, 0, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12081925709499136,[12, 0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR09LR : Box := [(65436699206263074,66026219018932111),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(12238635570170752,12918559768513571),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-10763603109415486,-10494513031680099),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]
def boxR09LRL : Box := [(65436699206263074,66026219018932111),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(12238635570170752,12918559768513571),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-10763603109415486,-10494513031680099),(2379734694199868,2549715743785573),(-2152720621883098,-1076360310941549)]
def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨18353567044136960,[12, 0, 9, 6, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10495494978097408,[5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1771895170109696,[12, 0, 6, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25590222879397376,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3764488256687360,[5, 12, 0, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12081925709499136,[12, 0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)
def boxR09LRR : Box := [(65436699206263074,66026219018932111),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(12238635570170752,12918559768513571),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-10763603109415486,-10494513031680099),(2549715743785573,2719696793371278),(-2152720621883098,-1076360310941549)]
def boxR09LRRL : Box := [(65436699206263074,66026219018932111),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(12238635570170752,12918559768513571),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-10763603109415486,-10494513031680099),(2549715743785573,2719696793371278),(-2152720621883098,-1076360310941549)]
def ruleR09LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR09LRRR : Box := [(65436699206263074,66026219018932111),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(12238635570170752,12918559768513571),(-6996342021120067,-6458161865649292),(5439393586742556,6119317785085375),(-10763603109415486,-10494513031680099),(2549715743785573,2719696793371278),(-2152720621883098,-1076360310941549)]
def ruleR09LRRR : FullHigh.Rule := .corner [⟨⟨18353567044136960,[12, 0, 9, 6, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10495494978097408,[5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1771895170109696,[12, 0, 6, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25590222879397376,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3764488256687360,[5, 12, 0, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12081925709499136,[12, 0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done .done))
def boxR09R : Box := [(64847179393594037,66026219018932111),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(12238635570170752,12918559768513571),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-10494513031680099,-10225422953944712),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]
def ruleR09R : FullHigh.Rule := .corner [⟨⟨18353567044136960,[12, 0, 9, 6, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10495494978097408,[5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1771895170109696,[12, 0, 6, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25590222879397376,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3764488256687360,[5, 12, 0, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12081925709499136,[12, 0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR10 : Box := [(63668139768255964,66026219018932111),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(12918559768513571,13598483966856391),(-7277941657468408,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-10233989160723940),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR11 : Box := [(58951981266903670,61310060517579817),(317456419122276257,318340698841279812),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-9418152720738551),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]
def boxR11L : Box := [(58951981266903670,61310060517579817),(317456419122276257,318340698841279812),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6727251943384680,-6592706904516986),(5439393586742556,6799241983428195),(-9687242798473938,-9418152720738551),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]
def ruleR11L : FullHigh.Rule := .corner [⟨⟨20928679875197440,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨24159769225545984,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨7544037197543168,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨19425107739641344,[0, 2, 7, 10, 1, 5]⟩,.terminal⟩] .done
def boxR11R : Box := [(58951981266903670,61310060517579817),(317456419122276257,318340698841279812),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6592706904516986,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-9418152720738551),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]
def boxR11RL : Box := [(58951981266903670,61310060517579817),(317456419122276257,318340698841279812),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6592706904516986,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-9418152720738551),(2039772595028458,2379734694199868),(-2152720621883098,-1076360310941549)]
def ruleR11RL : FullHigh.Rule := .corner [⟨⟨20928679875197440,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨24159769225545984,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨7544037197543168,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨19425107739641344,[0, 2, 7, 10, 1, 5]⟩,.terminal⟩] .done
def boxR11RR : Box := [(58951981266903670,61310060517579817),(317456419122276257,318340698841279812),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6592706904516986,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-9418152720738551),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]
def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR12 : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-11941172634638947,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨31436322987813632,[4, 0, 6, 2, 7, 10, 11]⟩,.terminal⟩,⟨⟨40621271050114304,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,0) (.branch (0,3) .done (.branch (1,3) (.branch (0,1) (.branch (0,0) .done (.branch (1,0) .done .done)) .done) .done)) .done))
def boxR13 : Box := [(66026219018932111,68384298269608258),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-1076360310941549,0)]
def boxR13L : Box := [(66026219018932111,68384298269608258),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,8839014578456653),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-1076360310941549,0)]
def boxR13LL : Box := [(66026219018932111,68384298269608258),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(8159090380113834,8839014578456653),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-1076360310941549,0)]
def ruleR13LL : FullHigh.Rule := .corner [⟨⟨49763916689750272,[5, 0, 2, 7, 1, 3]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22293677348177664,[5, 0, 6, 7, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR13LR : Box := [(66026219018932111,68384298269608258),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,8839014578456653),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-1076360310941549,0)]
def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 3, 5, 12]⟩,.terminal⟩] (.branch (0,1) (.branch (2,3) .done .done) .done)
def boxR13R : Box := [(66026219018932111,68384298269608258),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(8839014578456653,9518938776799473),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-1076360310941549,0)]
def ruleR13R : FullHigh.Rule := .corner [⟨⟨49763916689750272,[5, 0, 2, 7, 1, 3]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22293677348177664,[5, 0, 6, 7, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR14 : Box := [(58362461454234633,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12529990543743934,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 4]⟩,.terminal⟩] .done
def boxR15 : Box := [(60720540704910780,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done (.branch (2,1) (.branch (1,0) .done .done) .done)))
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04L,boxR04L),(ruleR04R,boxR04R),(ruleR05L,boxR05L),(ruleR05RL,boxR05RL),(ruleR05RRL,boxR05RRL),(ruleR05RRRLL,boxR05RRRLL),(ruleR05RRRLRL,boxR05RRRLRL),(ruleR05RRRLRR,boxR05RRRLRR),(ruleR05RRRR,boxR05RRRR),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08LL,boxR08LL),(ruleR08LR,boxR08LR),(ruleR08R,boxR08R),(ruleR09LL,boxR09LL),(ruleR09LRL,boxR09LRL),(ruleR09LRRL,boxR09LRRL),(ruleR09LRRR,boxR09LRRR),(ruleR09R,boxR09R),(ruleR10,boxR10),(ruleR11L,boxR11L),(ruleR11RL,boxR11RL),(ruleR11RR,boxR11RR),(ruleR12,boxR12),(ruleR13LL,boxR13LL),(ruleR13LR,boxR13LR),(ruleR13R,boxR13R),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((625,3908,4,0),boxR00),((625,3908,7,0),boxR01),((625,3908,9,0),boxR02),((625,3958,4,0),boxR03),((625,4046,4,0),boxR04),((625,4046,7,0),boxR05),((625,4109,2,0),boxR06),((625,4128,6,0),boxR07),((625,4495,0,0),boxR08),((625,4620,0,0),boxR09),((625,4620,2,0),boxR10),((625,4647,1,0),boxR11),((625,4876,14,0),boxR12),((625,4960,0,0),boxR13),((625,4965,0,0),boxR14),((625,4966,0,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 625 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 625 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (625,3908,4,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (625,3908,7,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (625,3908,9,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (625,3958,4,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (625,4046,4,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit
theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit
theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit
theorem geometryR05RRRLL : EfficientHigh.check ruleR05RRRLL boxR05RRRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR05RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRLL boxR05RRRLL).symm.trans geometryR05RRRLL) hit
theorem geometryR05RRRLRL : EfficientHigh.check ruleR05RRRLRL boxR05RRRLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR05RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRLRL boxR05RRRLRL).symm.trans geometryR05RRRLRL) hit
theorem geometryR05RRRLRR : EfficientHigh.check ruleR05RRRLRR boxR05RRRLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR05RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRLRR boxR05RRRLRR).symm.trans geometryR05RRRLRR) hit
theorem areaR05RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRLR 0 hit with left | right
  · exact areaR05RRRLRL p w left
  · exact areaR05RRRLRR p w right
theorem areaR05RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRL 8 hit with left | right
  · exact areaR05RRRLL p w left
  · exact areaR05RRRLR p w right
theorem geometryR05RRRR : EfficientHigh.check ruleR05RRRR boxR05RRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR05RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRR boxR05RRRR).symm.trans geometryR05RRRR) hit
theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRR 5 hit with left | right
  · exact areaR05RRRL p w left
  · exact areaR05RRRR p w right
theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 0 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : stationaryView.lookup (625,4046,7,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (625,4109,2,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (625,4128,6,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit
theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit
theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right
theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right
theorem source_R08 : stationaryView.lookup (625,4495,0,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit
theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit
theorem geometryR09LRRL : EfficientHigh.check ruleR09LRRL boxR09LRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR09LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRL boxR09LRRL).symm.trans geometryR09LRRL) hit
theorem geometryR09LRRR : EfficientHigh.check ruleR09LRRR boxR09LRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR09LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRR boxR09LRRR).symm.trans geometryR09LRRR) hit
theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRR 4 hit with left | right
  · exact areaR09LRRL p w left
  · exact areaR09LRRR p w right
theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 7 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right
theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 0 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right
theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right
theorem source_R09 : stationaryView.lookup (625,4620,0,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (625,4620,2,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit
theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit
theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit
theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right
theorem source_R11 : stationaryView.lookup (625,4647,1,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (625,4876,14,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit
theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit
theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right
theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := CloudMiddle.rule_of_checkRules batchRulesOK 30 rfl
theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right
theorem source_R13 : stationaryView.lookup (625,4960,0,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 31 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (625,4965,0,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 32 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (625,4966,0,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0625B004
